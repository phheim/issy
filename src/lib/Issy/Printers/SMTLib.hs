---------------------------------------------------------------------------------------------------
-- |
-- Module      : Issy.Printers.SMTLib
-- Description : SMTLib printer
-- Copyright   : (c) Philippe Heim, 2026
-- License     : The Unlicense
--
-- This module implements printing methods to the SMTLib (version 2) format.
---------------------------------------------------------------------------------------------------
{-# LANGUAGE Safe, LambdaCase #-}

---------------------------------------------------------------------------------------------------
module Issy.Printers.SMTLib
  ( toString
  , toQuery
  , toMultiQuery
  , funcToString
  , sortToString
  ) where

---------------------------------------------------------------------------------------------------
import qualified Data.Map as Map (toList)
import Data.Ratio (denominator, numerator)

import Issy.Logic.FOL (Constant(..), Function(..), Quantifier(..), Sort(..), Term(..))
import qualified Issy.Logic.FOL as FOL

---------------------------------------------------------------------------------------------------
-- Quantified Variable Naming
--
-- To name quantified variables we track the current nesting depth DEPTH
-- of the quantifiers and a unique name prefix. For each quantifier
-- the variable is names PREFIX ++ DEPTH. So given a de-Brunijn index I
-- the variables name is PREFIX ++ (DEPTH - I)
---------------------------------------------------------------------------------------------------
-- | Print a terms as an SMTlib term expression. For example, a term "x + 1 < 0" is printed as
-- "(< (x + 1) 0)". Non-boolean terms can be printed.
toString :: Term -> String
toString f = t2Term (FOL.unusedPrefix "qv" f ++ "x", 0) f

-- | Print a term as an SMTlib query. In constrast to 'toString' this includes declaring
-- the variables and asserting the term expression of the statements. Hence, the term should
-- be of boolean sort. However, non tactics or satisfiability checking command are printed.
-- For example, the term "x + 1 < 0" is printed as
-- "(declare-const x Int)(assert (< (x + 1) 0))".
toQuery :: Term -> String
toQuery f =
  declarationsToString f
    ++ "(assert "
    ++ toString f
    ++ ")"

-- | Print multiple terms as an SMTlib query. Similar to 'toQuery', but a common variable
--   declaration is followed by one assert per term.
toMultiQuery :: [Term] -> String
toMultiQuery fs =
  declarationsToString (FOL.andf fs)
    ++ concatMap
      (\f ->
        "(assert "
          ++ toString f
          ++ ")"
      )
      fs

-- | SMTLib represenation of the declartions for the variables in a term.
declarationsToString :: Term -> String
declarationsToString f =
  concatMap
  (\(v, t) ->
      case t of
        SFunc sargs starg ->
          "(declare-fun "
            ++ v
            ++ " ("
            ++ concatMap ((" " ++) . sortToString) sargs
            ++ " ) "
            ++ sortToString starg
            ++ ")"
        _ -> "(declare-const " ++ v ++ " " ++ sortToString t ++ ")")
  (Map.toList (FOL.bindings f))

-- | SMTLib representation of a sort symbol.
sortToString :: Sort -> String
sortToString =
  \case
    SBool -> "Bool"
    SInt -> "Int"
    SReal -> "Real"
    _ -> error "No real sorttype for functions exists"

t2Term :: (String, Int) -> Term -> String
t2Term a =
  \case
    Var v _ -> v
    QVar n ->
      let i = snd a - n - 1 -- -1 as we are nested inside the quantifier
       in if i < 0
            then error "Assertion: Unknown deBrunijn index"
            else fst a ++ show i
    Quant Forall t f -> "(forall ((" ++ hQwant t f
    Quant Exists t f -> "(exists ((" ++ hQwant t f
    Lambda t f -> "(lambda ((" ++ hQwant t f --Warning: This is non-standard!
    Func f [] -> funcToString f
    Func f args -> "(" ++ funcToString f ++ concatMap ((" " ++) . t2Term a) args ++ ")"
    Const (CInt n)
      | n >= 0 -> show n
      | otherwise -> "(- " ++ show (-n) ++ ")"
    Const (CReal r) -> "(/ " ++ show (numerator r) ++ " " ++ show (denominator r) ++ ")"
    Const (CBool b)
      | b -> "true"
      | otherwise -> "false"
  where
    hQwant t f =
      fst a ++ show (snd a) ++ " " ++ sortToString t ++ ")) " ++ t2Term (fst a, snd a + 1) f ++ ")"

-- | SMTLib representation of a function symbol.
funcToString :: Function -> String
funcToString =
  \case
    CustomF name _ _ -> name
    FAnd -> "and"
    FOr -> "or"
    FNot -> "not"
    FDistinct -> "distinct"
    FImply -> "=>"
    FIte -> "ite"
    FAdd -> "+"
    FMul -> "*"
    FDivReal -> "/"
    FEq -> "="
    FLt -> "<"
    FLte -> "<="
    FAbs -> "abs"
    FToReal -> "to_real"
    FMod -> "mod"
    FDivInt -> "div"
---------------------------------------------------------------------------------------------------
