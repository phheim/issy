---------------------------------------------------------------------------------------------------
-- |
-- Module      : Issy.Solver.Synthesis
-- Description : Synthesis and bookkeeping
-- Copyright   : (c) Philippe Heim, 2026
-- License     : The Unlicense
--
-- This module implements the methods to do synthesis. This includes bookkeeping the
-- necessary steps in the computation, as well as extracting a program from this stored
-- information.
---------------------------------------------------------------------------------------------------
{-# LANGUAGE Safe, LambdaCase #-}

---------------------------------------------------------------------------------------------------
module Issy.Solver.Synthesis
  ( SyBo
  , -- Creation
    empty
  , normSyBo
  , loopSyBo
  , summarySyBo
  , fromStayIn
  , -- Add steps
    enforceTo
  , enforceFromTo
  , enforceGenTo
  , callOn
  , callOnSt
  , returnOn
  , -- Modify
    mapTerms
  , replaceUF
  , -- Program
    Prog(..)
  , extractProg
  , printCProg
  , generateCProg
  ) where

---------------------------------------------------------------------------------------------------
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Issy.Prelude
-- import qualified Streaming.Prelude as S

import Issy.Config (generateProgram)
import qualified Issy.Games.Locations as Locs
import qualified Issy.Games.SymbolicState as SymSt
import qualified Issy.Games.Variables as Vars
import qualified Issy.Logic.FOL as FOL
import Issy.Logic.Reasoning (skolemize)
import qualified Issy.Logic.SMT as SMT
import qualified Issy.Printers.SMTLib as SMTLib
import Issy.Solver.GameInterface
import qualified Issy.Logic.FOL as SMT
import qualified Issy.Solver.Generalization as Gen
import Issy.Utils.Extra (mapSecond)
import Issy.Solver.Generalization (parameterVariable)

---------------------------------------------------------------------------------------------------
-- Bookkeeping
---------------------------------------------------------------------------------------------------
-- | Opaque bookkeeping data structure data stores information of the steps in the game solving.
data SyBo
  = SyBoNone
  -- ^ Indicates that no bookkeeping is done.
  | SyBoNorm Arena [BookType]
  -- ^ Conditionals in an arena. They are evaluate from the start
  -- of the list and for given locations and guards
  | SyBoLoop Arena LoopSyBo
  -- ^ Loop arena book-keeping
  | SyBoSummary SummarySyBo
  -- ^ Enforcement summary book-keeping
  deriving Show 

data SummarySyBo = SummarySyBo
  { metaVars :: [(Symbol, Sort)]
  , preCond :: Term
  -- ^ condition on the state variables
  -- which this summary can be called and for which
  -- we need to compute the Skolem functions
  , metaCond :: Term
  -- ^ condition on the Skolem function for the meta variables that has to
  -- hold for all states which satisfy 'preCond'
  , subProg :: SyBo
  -- ^ program that archive the sub condition. Note that this should only
  -- contain the constrains that the meta variables do not change
  }
  deriving Show

data LoopSyBo = LoopSyBo
  { loopLoc :: Loc
  -- ^ location of the loop game
  , loopLoc' :: Loc
  -- ^ copied location of the loop game
  , loopTrans :: [BookType]
  , loopToMain :: Map Loc Loc
  -- ^ maps loop locations EXCEPT loopLoc' to old locations
  , loopPrime :: Symbol
  -- ^ priming of the variables that are kept constant
  }
  deriving Show

-- | Actions that can be recorded
data BookType
  = Enforce Loc Term SymSt
  -- ^ enforce the given symbolic state
  | EnforceGen Loc Term SymSt (Maybe Integer) Bool Term [Gen.AttrStepType]
  -- ^ enforce the given symbolic state using generalization
  | SubProg [(Loc, Term)] SyBo
  -- ^ execute a sub-program/arena, like a loop arena part
  | Return Loc Term
  -- ^ return to a higher level, i.e. the part that called a sub program
  deriving Show

---------------------------------------------------------------------------------------------------
-- | Create the bookkeeping data structure that is always empty (and remain so).
-- This should only be used if no bookkeeping should be done.
empty :: SyBo
empty = SyBoNone

-- | Create the bookkeeping data structure for a normal arena.
normSyBo :: Config -> Arena -> SyBo
normSyBo conf arena
  | generateProgram conf = SyBoNorm arena []
  | otherwise = SyBoNone

-- | Create the bookkeeping for a loop arena. This methods needs
-- the loop arena, the location, the shadow location, the symbol used for priming the
-- constant variables for the step relation, as well as a mapping from location back to
-- locations from the original arena from which the loop-arena has been derived from.
loopSyBo :: Config -> Arena -> Loc -> Loc -> Symbol -> Map Loc Loc -> SyBo
loopSyBo conf arena loc loc' prime newToOld
  | generateProgram conf =
    SyBoLoop arena
      $ LoopSyBo
          {loopLoc = loc, loopLoc' = loc', loopTrans = [], loopPrime = prime, loopToMain = newToOld}
  | otherwise = SyBoNone

-- | Create the bookkeeping for enforcement summaries. This method needs the meta variables,
-- skolemization information to instantiate those, and the book kept information from the
-- summaries computation. The first part of the term pair is a condition on the state
-- variables where the summary can be called on and where we need to compute the Skolem
-- function. The second part is the condition for the Skolem functions for the meta variables
-- that has to hold for all states which satisfy the precondition.
summarySyBo :: [(Symbol, Sort)] -> (Term, Term) -> SyBo -> SyBo
summarySyBo _ _ SyBoNone = SyBoNone
summarySyBo metaVars (preCond, metaCond) subProg =
  SyBoSummary
    $ SummarySyBo {metaVars = metaVars, preCond = preCond, metaCond = metaCond, subProg = subProg}

---------------------------------------------------------------------------------------------------
-- | Append an enforcement step from a given location and term into a symbolic to the actions
-- inside a book kept data structure.
enforceTo :: Loc -> Term -> SymSt -> SyBo -> SyBo
enforceTo loc cond trg = addTrans $ Enforce loc cond trg

-- | Like 'enforceTo' but where the starting condition is an entire symbolic state.
enforceFromTo :: SymSt -> SymSt -> SyBo -> SyBo
enforceFromTo src trg = chainOn (\loc cond -> enforceTo loc cond trg) src

-- | Append an generalized enforcement step from a given location and term into a symbolic 
-- to the actions inside a book kept data structure.
enforceGenTo :: Loc -> Term -> SymSt -> Maybe Integer -> Bool -> Term -> [Gen.AttrStepType] -> SyBo -> SyBo
enforceGenTo loc cond trg bound subset genTerm stepsTrace = addTrans $ EnforceGen loc cond trg bound subset genTerm stepsTrace

-- | Append calling a sub-part given a location and term as a guard.
callOn :: Loc -> Term -> SyBo -> SyBo -> SyBo
callOn loc cond sub = addTrans $ SubProg [(loc, cond)] sub

-- | Like 'callOn' but where the guard is an entire symbolic state.
callOnSt :: SymSt -> SyBo -> SyBo -> SyBo
callOnSt src sub = case retList of 
    [] -> id
    _  -> addTrans $ SubProg retList sub
  where
    retList = filter ((/= FOL.false) . snd) $ SymSt.toList src 

-- | When in a symbolic state, return to the caller.
returnOn :: SymSt -> SyBo -> SyBo
returnOn = chainOn (\loc cond -> addTrans (Return loc cond))

-- | Create a new book keeping data structure that from a source symbolic state enforces to stay
-- in a target symbolic state.
fromStayIn :: Config -> Arena -> SymSt -> SymSt -> SyBo
fromStayIn conf arena src trg = enforceFromTo src trg $ normSyBo conf arena

addTrans :: BookType -> SyBo -> SyBo
addTrans tran =
  \case
    SyBoNone -> SyBoNone
    SyBoNorm arena trans -> SyBoNorm arena $ tran : trans
    SyBoLoop arena prog -> SyBoLoop arena $ prog {loopTrans = tran : loopTrans prog}
    SyBoSummary _ -> error "assert: summaries have to be called immediatley"

chainOn :: (Loc -> Term -> SyBo -> SyBo) -> SymSt -> SyBo -> SyBo
chainOn f st =
  \case
    SyBoNone -> SyBoNone
    init ->
      let retList = filter ((/= FOL.false) . snd) $ SymSt.toList st
       in foldl (\a (loc, cond) -> f loc cond a) init retList

---------------------------------------------------------------------------------------------------
-- | Map all terms that appear in a book keeping data structure.
mapTerms :: (Term -> Term) -> SyBo -> SyBo
mapTerms f =
  \case
    SyBoNone -> SyBoNone
    SyBoNorm arena trans -> SyBoNorm arena $ map mapTrans trans
    SyBoLoop arena prog -> SyBoLoop arena $ prog {loopTrans = map mapTrans (loopTrans prog)}
    SyBoSummary sum -> SyBoSummary $ sum {subProg = mapTerms f (subProg sum)}
  where
    mapTrans = \case
        Enforce loc cond st -> Enforce loc (f cond) (SymSt.map f st)
        EnforceGen loc cond st b sub t mst -> EnforceGen loc (f cond) (SymSt.map f st) b sub (f t) mst
        Return loc cond -> Return loc (f cond)
        SubProg locConds sub -> SubProg (mapSecond f locConds) (mapTerms f sub)

-- | Instantiate an uninterpreted function in a book keeping data structure
-- with a concrete body. This is usually used to instantiate the step relation
-- after acceleration. For further details how this instantiation works see
-- 'FOL.replaceUF'.
replaceUF :: Symbol -> [Symbol] -> Term -> SyBo -> SyBo
replaceUF name argVars body = mapTerms $ FOL.replaceUF name argVars body

symbols :: SyBo -> Set Symbol
symbols =
  \case
    SyBoNone -> Set.empty
    SyBoNorm arena trans ->
      Set.unions
        $ usedSymbols arena
            : map symbolsBT trans
    SyBoLoop arena prog ->
      Set.unions
        $ usedSymbols arena
            : Set.map (loopPrime prog ++) (stateVars arena)
            : map symbolsBT (loopTrans prog)
    SyBoSummary sum ->
      Set.unions
        [ Set.fromList (map fst (metaVars sum))
        , FOL.symbols (preCond sum)
        , FOL.symbols (metaCond sum)
        , symbols (subProg sum)
        ]

symbolsBT :: BookType -> Set Symbol
symbolsBT =
  \case
    Enforce _ cond st -> Set.unions 
                          $ FOL.symbols cond 
                            : (map (FOL.symbols . snd) $ SymSt.toList st)
    EnforceGen _ cond st _ _ _ _ -> Set.unions 
                                  $ FOL.symbols cond 
                                    : (map (FOL.symbols . snd) $ SymSt.toList st)
    Return _ cond -> FOL.symbols cond
    SubProg locConds prog -> Set.unions
                              $ symbols prog
                                  : map (FOL.symbols . snd) locConds

getArena :: SyBo -> Arena
getArena =
  \case
    SyBoNone -> error "assert: unreachable code"
    SyBoNorm arena _ -> arena
    SyBoLoop _ _ -> error "assert: as this is meant to be called, this is proably bad"
    SyBoSummary _ -> error "assert: as this is meant to be called, this is proably bad"

getVars :: SyBo -> Variables
getVars = vars . getArena

---------------------------------------------------------------------------------------------------
-- Programs
---------------------------------------------------------------------------------------------------
-- | Representation of an abstract program that represents a system player strategy.
-- Note that the evaluation what a step is in e.g. an arena depends on the occurrence of
-- a read. The current state is considered at a read, then the input variables are updated,
-- and then some computation done (that changes the state). The update state (i.e. the primed
-- state variables) are those just before the next read. To be sound, a read must always occur.
data Prog
  = Abort
  -- ^ A placeholder that should never be reached.
  -- If this is reached that means that either there is a bug in the synthesis tool
  -- or the assumptions of the specification have been violated.
  | Read
  -- ^ Read and set the input variables and evaluate the state.
  | InfLoop Prog
  -- ^ An infinite loop for a program part.
  | Break
  -- ^ Break out of a loop.
  | Continue
  -- ^ Restart a loop at the start of the loop body.
  | Declare Symbol Sort
  -- ^ A declaration of a variable.
  | Cond Term Prog
  -- ^ A condition for a program part.
  | Sequence [Prog]
  -- ^ Sequence of program parts.
  | PAssign [(Symbol, Sort, Term)]
  -- ^ Parallel assignment to variables.

-- | Create a simple sequential assign.
assign :: Symbol -> Sort -> Term -> Prog
assign var sort term = PAssign [(var, sort, term)]

-- | Tie together 'extractProg' and 'printCProg' to compute a program and print
-- it as a C program.
generateCProg :: Config -> Loc -> SyBo -> IO String
generateCProg conf init sybo = uncurry printCProg <$> extractProg conf init sybo

---------------------------------------------------------------------------------------------------
-- Translation to program
---------------------------------------------------------------------------------------------------
-- | Compute an abstract program out of a bookkeeping data structure. This is very
-- computation heavy and might include Skolem function computation.
extractProg :: Config -> Loc -> SyBo -> IO (Variables, Prog)
extractProg conf init sybo = do
  conf <- pure $ setName "Synth" conf
  let locVar = FOL.uniquePrefix "prog_counter" $ symbols sybo
  initAssign <- extractInit conf init sybo
  prog <- extractPG conf locVar sybo
  prog <-
    pure $ Sequence [Declare locVar FOL.SInt, assign locVar FOL.SInt (toLoc init), initAssign, prog]
  pure (getVars sybo, prog)

extractInit :: Config -> Loc -> SyBo -> IO Prog
extractInit conf init sybo = do
  let arena = getArena sybo
  model <- SMT.satModel conf $ dom arena init
  model <- pure $ fromMaybe (error "assert: should not happen as game would be blocking") model
  pure $ PAssign $ map (\(v, t) -> (v, sortOf arena v, t)) $ Map.toList $ FOL.modelToMap model

extractPG :: Config -> Symbol -> SyBo -> IO Prog
extractPG conf locVar =
  \case
    SyBoNone -> error "assert: this should not be there when extracting a program"
    SyBoNorm arena trans -> do
      trans <- mapM (extractTT conf locVar arena Nothing) $ reverse trans
      pure $ InfLoop $ Sequence $ trans ++ [Abort]
    SyBoLoop arena prog -> do
      let loopBack =
            Cond (isLoc locVar (loopLoc' prog)) $ assign locVar FOL.SInt (toLoc (loopLoc prog))
      let copyVarDecs =
            map (\v -> Declare (loopPrime prog ++ v) (sortOf arena v)) $ Vars.stateVarL $ vars arena
      let copyVars =
            Cond (isLoc locVar (loopLoc prog))
              $ PAssign
              $ map (\v -> (loopPrime prog ++ v, sortOf arena v, Vars.mk (vars arena) v))
              $ Vars.stateVarL
              $ vars arena
      let mapLoc l = Map.findWithDefault (error "assert: unreachable code") l $ loopToMain prog
      trans <- mapM (extractTT conf locVar arena (Just mapLoc)) $ reverse $ loopTrans prog
      let loop = InfLoop $ Sequence $ loopBack : copyVars : trans ++ [Abort]
      pure $ Sequence $ copyVarDecs ++ [loop]
    SyBoSummary sum -> do
      lgd conf ["Skolemize", SMTLib.toString (metaCond sum)]
      skolems <- skolemize conf (metaVars sum) Map.empty (preCond sum) (metaCond sum)
      let metaDec = map (uncurry Declare) $ metaVars sum
      let metaCopy = PAssign $ map (\(v, s) -> (v, s, skolems ! v)) $ metaVars sum
      subProg <- extractPG conf locVar $ subProg sum
      pure $ Sequence $ metaDec ++ [metaCopy, subProg]

extractTT :: Config -> Symbol -> Arena -> Maybe (Loc -> Loc) -> BookType -> IO Prog
extractTT conf locVar arena mapLoc = 
  \case
    Return loc cond -> do
      condStmt <- Cond <$> buildCond loc cond
      case mapLoc of
        Nothing -> pure $ condStmt Break
        Just mapLoc ->
          pure $ condStmt $ Sequence [assign locVar FOL.SInt (toLoc (mapLoc loc)), Break]
    SubProg locConds sub -> do
      condStmt <- Cond <$> buildMultiLocCond locConds
      sub <- extractPG conf locVar sub
      pure $ condStmt $ Sequence [sub, Continue]
    Enforce loc cond target -> do
      lgd conf ["Extracting program for enforcement step in", locName arena loc]
      lgv conf ["target: ", strSt arena target]
      condStmt <- Cond <$> buildCond loc cond
      assigns <- syntCPre conf arena locVar Locs.toNumber loc cond target
      assigns <-
        pure
          $ PAssign
          $ map (\(v, t) -> (v, varSort locVar arena v, t))
          $ filter (uncurry isProperAssign) assigns
      pure $ condStmt $ Sequence [Read, assigns, Continue]
    EnforceGen loc cond target bound subset genTerm stepsTrace -> do
      condStmt <- Cond <$> buildCond loc cond
      loop <- extractGenProg conf locVar arena loc target bound [] subset genTerm stepsTrace
      pure $ condStmt $ Sequence [loop, Continue]

  where
    buildCond loc cond = do
        cond <- SMT.simplify conf cond
        unless (FOL.quantifierFree cond)
          $ die
          $ "synthesis failure: could not qelim" ++ SMTLib.toString cond
        pure $ FOL.andf [isLoc locVar loc, cond]
    buildMultiLocCond locConds = FOL.orf <$> mapM (uncurry buildCond) locConds


extractGenProg :: Config -> Symbol -> Arena -> Loc -> SymSt -> (Maybe Integer) -> [(Symbol, Maybe Integer)] -> Bool -> Term -> [Gen.AttrStepType] -> IO Prog
extractGenProg conf locVar arena loc target bound extraParams subset genTerm stepsTrace = do
  lgd conf ["Extracting program for generalization step."]
  lgd conf ["loc: ", locName arena loc]
  lgd conf ["target: ", strSt arena target]
  lgd conf ["genTerm: ", SMTLib.toString genTerm]
  lgd conf ["TRACE ", show stepsTrace] 
  -- let zeroStep = SymSt.disj target loc (FOL.setSymbolTo Gen.parameterVariable (FOL.minusT [FOL.ivarT Gen.parameterVariable,  FOL.intConst 1]) genTerm)
  -- let zeroStep = set target loc (FOL.setSymbolTo Gen.parameterVariable (FOL.minusT [FOL.ivarT Gen.parameterVariable,  FOL.intConst 1]) genTerm)
  let zeroStep = set target loc lowerGenTerms
  stepAssigns <- run zeroStep stepsTrace
  let targetCheck = Sequence $ map (\(l,c) -> Cond (FOL.andf [isLoc locVar l, c]) Break) $ SymSt.toList target
  lgd conf ["target: ", strSt arena target] 
  pure $ InfLoop $ Sequence $ [targetCheck] ++ stepAssigns
  where
    -- subset = False -- compute or store
    params = Gen.parameterVariable : map fst extraParams

    lowerGenTerms = FOL.andf[if subset then lowerGenTermsSubset else lowerGenTermsNoSubset, paramsBound]
    lowerGenTermsNoSubset = FOL.exists [symJ] (FOL.andf [FOL.geqT pVarJ (FOL.intConst 0), FOL.ltT pVarJ pVar, FOL.setSymbolTo parameterVariable pVarJ genTerm])
    lowerGenTermsSubset = FOL.setSymbolTo parameterVariable pVarPrev genTerm
    paramBound pBound = case pBound of
      Nothing -> FOL.geqT pVar (FOL.intConst 0)
      Just b -> FOL.andf [FOL.geqT pVar (FOL.intConst 0), FOL.leqT pVar (FOL.intConst b)]
    paramsBound = FOL.andf $ map (paramBound.snd) extraParams
    pVar = FOL.ivarT parameterVariable
    pVarPrev = pVar `FOL.subT` (FOL.intConst 1)
    pVarPrev2 = pVar `FOL.subT` (FOL.intConst 2)
    pVarJ = FOL.ivarT symJ
    symJ = "param$$j"

    lastStep = Gen.attrStepTypeSt $ last stepsTrace
    notLowerParam = if subset then notLowerParamSubset else notLowerParamNoSubset
    notLowerParamSubset l = FOL.neg $ FOL.setSymbolTo parameterVariable pVarPrev2 (SymSt.get lastStep l)
    notLowerParamNoSubset l = FOL.forAll [symJ] (FOL.andf [FOL.geqT pVarJ (FOL.intConst 0), FOL.ltT pVarJ pVarPrev] `FOL.impl` FOL.neg (FOL.setSymbolTo parameterVariable pVarJ (SymSt.get lastStep l)))

    level curr prev l = FOL.andf[SymSt.get curr l, FOL.neg (SymSt.get prev l), notLowerParam l]
    levelSt curr prev = SymSt.symSt (locations arena) (level curr prev)

    run _st [] = pure []
    run st (Gen.ASCPreS nextSt : mst) = do
      lgd conf ["Extract cpre step in trace ", show loc]
      -- next <- SymSt.simplifyStrong conf $ cpreS Sys arena st
      -- let nextSt = SymSt.disjS st next
      let cond = levelSt nextSt st
      prog <- stepAssignmentsS (cond, st)
      (prog:) <$> run nextSt mst
    run st (Gen.ASMacro ms k nextSt : mst) = do
      lgd conf ["Extract macro step in generalization in location", show loc]
      let cond = levelSt nextSt st
      (prog, _cpreM) <- extractMacroStep conf locVar arena st cond bound k ms
      -- let nextSt = SymSt.disjS st cpreM
      (prog:) <$> run nextSt mst


    stepAssignmentsS (condParam, target) = do -- TODO: this builds implementations for more locations than necessary.
      let locConds = SymSt.toList condParam
      locConds' <- filterM (\(_, c) -> SMT.sat conf c) locConds
      assigns <- mapM (stepAssignments target) locConds'
      pure $ Sequence assigns
 
    stepAssignments target (loc, condParamLoc) = do
      condParamLoc' <- SMT.simplifyStrongConfigurable conf 1 $ FOL.andf [paramsBound, condParamLoc]
      assigns <- syntCPreGen conf arena locVar ((Gen.parameterVariable,bound):extraParams) Locs.toNumber loc condParamLoc' target
      assigns <-
        pure
          $ PAssign
          $ map (\(v, t) -> (v, varSort locVar arena v, t))
          $ filter (uncurry isProperAssign) assigns
      cond <- SMT.simplifyStrongConfigurable conf 1 $ SMT.exists params condParamLoc'
      let condStmt = Cond $ FOL.andf [isLoc locVar loc, cond]
      pure $ condStmt $ Sequence [Read, assigns, Continue]

extractMacroStep :: Config -> Symbol -> Arena -> SymSt -> SymSt -> (Maybe Integer) -> Term -> Gen.MacroStep -> IO (Prog, SymSt)
extractMacroStep conf locVar arena target entryCond bound paramOffset macroStep = do
  lgd conf ["Added by macro step", strSt arena appliedConcl]
  -- The param1 should have the same ghost value in base, concl, and genTerm.
  let targetCheck' = FOL.andf [FOL.ivarT Gen.parameterVariable `FOL.geqT` FOL.intConst 1, appliedBase, get target loc]
  lgd conf ["targetCheck' ", SMTLib.toString targetCheck']
  targetCheck <- SMT.simplifyStrongConfigurable conf 1 $ SMT.exists [Gen.parameterVariable] targetCheck'
  lgd conf ["targetCheck ",SMTLib.toString targetCheck]
  let targetC = SymSt.symSt (locations arena) (\l' -> if loc == l' then targetCheck else FOL.false)
  
  let genTerm' = FOL.setSymbolTo Gen.parameterVariable0 (FOL.ivarT Gen.parameterVariable) genTerm
  lgd conf ["genTerm'  ",SMTLib.toString genTerm']
  
  -- Note: macro steps are always unbouned and
  -- they assume either a subset rel or a param decrease by exactly one.
  loopProg <- extractGenProg conf locVar arena loc targetC Nothing [(Gen.parameterVariable1, bound)] True genTerm' tr

  let condParamLoc' = FOL.andf [FOL.ivarT Gen.parameterVariable `FOL.geqT` FOL.intConst 1, get appliedConcl loc, get entryCond loc]
  cond <- SMT.simplifyStrongConfigurable conf 1 $ SMT.exists [Gen.parameterVariable] condParamLoc'
  lgd conf ["cond ", SMTLib.toString cond]

  let condStmt = Cond $ FOL.andf [isLoc locVar loc, cond]
  let prog = condStmt $ Sequence [loopProg, Continue]
  pure (prog, appliedConcl)
  where
    concl = Gen.msConclusion macroStep
    appliedConcl = toSymSt $ applyOffset concl
    loc = Gen.msLoc macroStep
    base = Gen.msBase macroStep
    appliedBase = applyOffset base
    genTerm = Gen.msGenTerm macroStep
    tr = Gen.msStepTrace macroStep
    applyOffset = FOL.setSymbolTo Gen.parameterVariable1 (FOL.addT [FOL.ivarT Gen.parameterVariable, paramOffset])
    toSymSt t = SymSt.symSt (locations arena) (\l' -> if loc == l' then t else FOL.false)

varSort :: Symbol -> Arena -> Symbol -> Sort
varSort locVar arena var
  | locVar == var = FOL.SInt
  | otherwise = sortOf arena var

isLoc :: Symbol -> Loc -> Term
isLoc locVar l = FOL.var locVar FOL.SInt `FOL.equal` toLoc l

toLoc :: Loc -> Term
toLoc = FOL.Const . FOL.CInt . Locs.toNumber

isProperAssign :: Symbol -> Term -> Bool
isProperAssign name =
  \case
    FOL.Var vname _ -> name /= vname
    _ -> True

---------------------------------------------------------------------------------------------------
-- Printing
---------------------------------------------------------------------------------------------------
-- | Print an abstract program as a C program.
printCProg :: Variables -> Prog -> String
printCProg vars prog =
  unlines $ makeHead vars ++ ["void main() {"] ++ indent (printStmt prog) ++ ["}"]

makeHead :: Variables -> [String]
makeHead vars =
  let inputDecl = map (\v -> Declare v (Vars.sortOf vars v)) $ Vars.inputL vars
      stateDecl = map (\v -> Declare v (Vars.sortOf vars v)) $ Vars.stateVarL vars
   in ["#include <stdlib.h>"]
        ++ concatMap printStmt inputDecl
        ++ ["void read_inputs() { /* INSERT HERE */ }"]
        ++ concatMap printStmt stateDecl

printStmt :: Prog -> [String]
printStmt =
  \case
    Declare var sort -> [toCType sort ++ " " ++ var ++ ";"]
    InfLoop prog -> "for(;;)" : indent (printStmt prog)
    Cond term prog -> ("if (" ++ printTerm term ++ ")") : indent (printStmt prog)
    Sequence prog -> ["{"] ++ indent (concatMap printStmt prog) ++ ["}"]
    PAssign [] -> [";"]
    PAssign [(var, _, term)] -> [asgn var (printTerm term)]
    PAssign assigns ->
      let copyPrefix =
            FOL.uniquePrefix "temp_copy_"
              $ Set.unions
              $ map (\(v, _, t) -> v `Set.insert` FOL.symbols t) assigns
       in ["{"]
            ++ map (declCA copyPrefix) assigns
            ++ map (\(v, _, _) -> asgn v (copyPrefix ++ v)) assigns
            ++ ["}"]
    Break -> ["break;"]
    Continue -> ["continue;"]
    Abort -> ["abort();"]
    Read -> ["read_inputs();"]
  where
    declCA pref (v, s, t) = toCType s ++ " " ++ pref ++ v ++ " = " ++ printTerm t ++ ";"
    asgn v t = v ++ " = " ++ t ++ ";"

toCType :: FOL.Sort -> String
toCType =
  \case
    FOL.SInt -> "int"
    FOL.SReal -> "double"
    FOL.SBool -> "bool"
    _ -> error "assert: this should really not be reached"

indent :: [String] -> [String]
indent = map ("  " ++)

printTerm :: Term -> String
printTerm =
  \case
    FOL.Var v _ -> v
    FOL.Func (FOL.CustomF name _ _) _ -> error $ "assert: unreachable code, found " ++ name
    FOL.QVar _ -> error "assert: unreachable code"
    FOL.Quant {} -> error "assert: unreachable code"
    FOL.Lambda _ _ -> error "assert: unreachable code"
    FOL.Const (FOL.CInt n) -> show n
    FOL.Const (FOL.CReal r) -> "(" ++ show (numerator r) ++ ".0 / " ++ show (denominator r) ++ ".0)"
    FOL.Const (FOL.CBool b)
      | b -> "true"
      | otherwise -> "false"
    FOL.Func func args ->
      case (SMTLib.funcToString func, args) of
        ("abs", [arg]) -> "(abs(" ++ printTerm arg ++ "))"
        ("to_real", [arg]) -> "((double)(" ++ printTerm arg ++ "))"
        ("-", [arg]) -> "(- (" ++ printTerm arg ++ "))"
        ("not", [arg]) -> "(!(" ++ printTerm arg ++ "))"
        ("ite", [c, th, el]) ->
          "(" ++ printTerm c ++ " ? " ++ printTerm th ++ " : " ++ printTerm el ++ ")"
        ("=", args) -> mulOp "==" args
        ("mod", args) -> mulOp "%" args
        ("div", args) -> mulOp "/" args
        ("and", args) -> mulOp "&&" args
        ("or", args) -> mulOp "||" args
        (name, arg)
          | name `elem` ["+", "*", "-", "/", "<=", ">=", "<", ">"] -> mulOp name args
          | otherwise ->
            error
              $ "assert: cannot convert " ++ name ++ " with " ++ show (length arg) ++ " arguments"
  where
    mulOp op =
      \case
        [] -> error "assert: found empty function"
        x:xr -> "(" ++ printTerm x ++ " " ++ concatMap (\y -> (op ++ " ") ++ printTerm y) xr ++ ")"
---------------------------------------------------------------------------------------------------
