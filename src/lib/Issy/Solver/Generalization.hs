---------------------------------------------------------------------------------------------------
-- |
-- Module      : Issy.Solver.Generalization
-- Description : Top-level attractor generalization
-- Copyright   : (c) Benedikt Maderbacher, 2026
-- License     : The Unlicense
--
-- This module provides attractor generalization and interfaces with external term generalization.
---------------------------------------------------------------------------------------------------
{-# LANGUAGE Safe, LambdaCase #-}

---------------------------------------------------------------------------------------------------
module Issy.Solver.Generalization
  ( generalizeAttractorSteps
  , generalizeGeneralizationMacroSteps
  , AttrStepType(..)
  , attrStepTypeSt
  , MacroStep(..)
  , cpreMacroS
  , canGen
  , parameterVariable
  , parameterVariable0
  , parameterVariable1
  , cpreStepsGen
  , skips
  ) where

---------------------------------------------------------------------------------------------------
import qualified Streaming.Prelude as S
import Issy.Prelude
import Data.Maybe (catMaybes)
import Data.Foldable (find)
import System.Process (readProcessWithExitCode)
import qualified Data.Set as Set

import Issy.Solver.GameInterface
import Issy.Games.SymbolicState (disjS)
import Issy.Logic.FOL (setSymbolTo, intConst, exists, forAll, andf, impl, neg, ivarT, subT, geqT, leqT, ltT, Function (FOr), Term (Func))
import qualified Issy.Logic.FOL as FOL
import qualified Issy.Logic.SMT as SMT
import Issy.Utils.Extra (firstLine)
import Issy.Config (extGenTimeOut, extGenScript)
import qualified Issy.Parsers.SMTLib as SMTLib
import qualified Issy.Printers.SMTLib as SMTLib
import qualified Issy.Games.SymbolicState as SymSt

---------------------------------------------------------------------------------------------------

-- | Candidate terms for generalization in reverse chronological order (newest first)
type Slice = [Term]

-- type MacroStep = (Loc, (Term, Term, Term))
data MacroStep = MacroStep
  { msLoc :: Loc,
    msBase :: Term,
    msGenTerm :: Term,
    msConclusion :: Term,
    msStepTrace :: [AttrStepType]
  }
  deriving Show
type MacroSteps = [MacroStep]

data AttrStepType = ASCPreS SymSt | ASMacro MacroStep Term SymSt
  deriving Show

attrStepTypeSt :: AttrStepType -> SymSt
attrStepTypeSt = \case
  ASCPreS st -> st
  ASMacro _ _ st -> st

showMacroStep :: MacroStep -> String
showMacroStep ms = 
  "(" ++ loc ++ "," ++ base ++ ", " ++ gen2 ++ ", " ++ concl ++ "," ++ trace ++ ")"
  where
    loc = show $ msLoc ms
    base = SMTLib.toString $ msBase ms
    gen2 = SMTLib.toString $ msGenTerm ms
    concl = SMTLib.toString $ msConclusion ms
    trace = show $ msStepTrace ms

generalizeAttractorSteps :: Config -> MacroSteps -> Int -> Int -> Player -> Arena -> Loc -> SymSt -> [SymSt] -> IO ([(Term, Maybe Integer, Bool, Term, [AttrStepType])])
generalizeAttractorSteps conf ms cpreSteps maxSkips player arena loc reach history = do
  lgd conf ["Try generalization with", show cpreSteps, "cpre steps and |hist|=", show.length $ history]
  largeGen <- S.each (enumerateFullCandidates maxSkips locHistory)
    & genPipeline
    & S.head_
  case largeGen of
    (Just g)  -> pure $ [g]
    Nothing -> do
      gens <- S.each (enumerateSliceCandidates maxSkips locHistory)
        & genPipeline
        & S.toList_
      pure gens
  where
    locHistory = map (flip get loc) history
    genPipeline = S.mapMaybeM (tryGeneralizeSlice conf)
        >>> S.mapMaybeM (checkGeneralization conf ms True cpreSteps player arena loc reach)
        >>> S.mapM applyGen
    applyGen (sub, bound, t, stepsTrace) = do
      a <- applyGeneralization conf (sub,bound,t)
      pure (a, bound, sub, t, stepsTrace)

-- | Search for all feasible slices that could be generalized
enumerateSliceCandidates :: Int -> [Term] -> [Slice]
enumerateSliceCandidates maxSkips locHistory = 
  skippingLatest =<< [0..maxSkips]
  where
    skippingLatest n = let 
      trace = take sliceLength $ skipping n
      l = length trace
      in if l == sliceLength then enumCombinations trace else []
    skipping n = catMaybes . zipWith ($) (cycle $ Just : replicate n (const Nothing)) $ locHistory
    disjuncts = \case
      Func FOr ts -> ts
      t -> [t] 
    enumCombinations trace =
      filter checkNotAllEq . traverse disjuncts $ trace

enumerateFullCandidates :: Int -> [Term] -> [Slice]
enumerateFullCandidates maxSkips locHistory = 
  skippingLatest =<< [0..maxSkips]
  where
    skippingLatest n = let 
      trace = take sliceLength $ skipping n
      l = length trace
      in if l == sliceLength then fullFormulaWithDisjuncts trace else []
    skipping n = catMaybes . zipWith ($) (cycle $ Just : replicate n (const Nothing)) $ locHistory
    fullFormulaWithDisjuncts trace = 
      if any ((>1).length) . map disjuncts $ trace then [trace] else []
    disjuncts = \case
      Func FOr ts -> ts
      t -> [t] 

checkSubsetGenTerm :: Config -> Term -> IO Bool
checkSubsetGenTerm conf t = do
  SMT.valid conf $ tLower `impl` (andf [pVar `geqT` intConst 1, t])
  where
    tLower = setSymbolTo parameterVariable pVarPrev t
    pVar = ivarT parameterVariable
    pVarPrev = pVar `subT` (intConst 1)

checkNotAllEq :: Slice -> Bool
checkNotAllEq slice = 
  not $ all (uncurry (==)) stepPairs
  where
    stepPairs = zip slice (tail slice)

-- | Call the external generalizer
tryGeneralizeSlice :: Config -> Slice -> IO (Maybe (Bool, Term))
tryGeneralizeSlice conf slice = do
  gen <- tryGeneralizeExt conf (extGenTimeOut conf) (reverse slice)
  let genParam = find (elem parameterVariable . FOL.frees) gen -- reject results without the parameter, they were created from a slice where all element are equal.
  case genParam of
    Just gen -> do
      subset <- checkSubsetGenTerm conf gen
      pure $ Just (subset, gen)
    Nothing -> pure Nothing


applyGeneralization :: Config -> (Bool, Maybe Integer, Term) -> IO Term
applyGeneralization conf (hasSubsetRel, bound, term) = case (hasSubsetRel,bound) of 
  (True, Just bound) -> pure $ setSymbolTo parameterVariable (intConst bound) term
  (False, Just bound) -> SMT.simplify conf $ exists [parameterVariable] (andf 
    [
      ivarT parameterVariable `geqT` intConst 0
    , ivarT parameterVariable `leqT` intConst bound
    , term
    ])
  (_, Nothing) -> SMT.simplify conf $ exists [parameterVariable] (andf [(ivarT parameterVariable `geqT` intConst 0), term])


-- | The name of the parameter variable introduced by the external term generalizer.
parameterVariable :: Symbol
parameterVariable = "param$$"

checkGeneralization :: Config -> MacroSteps -> Bool -> Int -> Player -> Arena -> Loc -> SymSt -> (Bool, Term) -> IO (Maybe (Bool, Maybe Integer, Term, [AttrStepType]))
checkGeneralization conf ms allowBounded cpreSteps p ar loc st (subset, t) = do
  let stLowerGen = (set st loc lowerGenTerms)
  checkRes <- run cpreSteps macroStepsMax [] stLowerGen
  case checkRes of
    Left (trace, finalState, ce) | allowBounded -> do
      boundedRes <- tryBoundedGen ce finalState
      case boundedRes of
        Nothing -> pure Nothing
        Just (newGenTerm, bound) -> pure . Just $ (subset, bound, newGenTerm, trace)
    Left _ -> 
      pure Nothing
    Right trace -> do
      lgd conf ["(Slice) generalization succeeded."]
      pure . Just $ (subset, Nothing, t, trace)
  where
    run :: Int -> Int -> [AttrStepType] -> SymSt -> IO (Either ([AttrStepType], SymSt, Model) [AttrStepType])
    run cpreCnt macroCnt trace state = do
      let initalization = length trace == 0
      when (not initalization) $ lgd conf ["Checking generalization of term", SMTLib.toString t, "for", show (cpreSteps - cpreCnt), "cpre steps and ", show (macroStepsMax - macroCnt), "macro steps."]
      m <- if initalization then pure . Just $ FOL.emptyModel else checkComplete state
      case m of
        Nothing -> pure $ Right trace
        Just ce -> if cpreCnt <= 0 && macroCnt <= 0 then
          pure $ Left (trace, state, ce)
          else if macroCnt > 0 then do
            macroStepRes <- stepMacro state
            case macroStepRes of
              Just (cpreState, kVal, ms) -> do
                newState <- SymSt.simplify conf $ cpreState `disjS` state
                run cpreCnt (macroCnt-1) (trace++[ASMacro ms kVal newState]) newState
              Nothing -> runCpreStep cpreCnt macroCnt trace state ce
          else runCpreStep cpreCnt macroCnt trace state ce

    runCpreStep cpreCnt macroCnt trace state ce =
      if (cpreCnt > 0) then do
        let cpreState = stepCpre state
        newState <- SymSt.simplify conf $ cpreState `disjS` state
        run (cpreCnt-1) macroCnt (trace++[ASCPreS newState]) newState
      else
        pure $ Left (trace, state, ce)

    checkComplete :: SymSt -> IO (Maybe Model)
    checkComplete state = do
      let preLowerGenLoc = state `get` loc
      let decreaseCond = andf [geqT pVar (intConst 1), t, neg lowerGenTerms,  neg preLowerGenLoc]
      SMT.satModel conf decreaseCond


    stepCpre :: SymSt -> SymSt
    stepCpre state = cpreS p ar state

    stepMacro :: SymSt -> IO (Maybe (SymSt, Term, MacroStep))
    stepMacro state = cpreMacroS conf ms p ar (Just parameterVariable) Nothing state  -- Note: do not assume an upper bound for the paramter when initially checking a generalization.

    tryBoundedGen :: Model -> SymSt -> IO (Maybe (Term, Maybe Integer))
    tryBoundedGen ce state = do
        let bound = FOL.modelToMap ce !? parameterVariable
        lgd conf ["Failed at param=", show bound]
        case bound of
          Just (FOL.Const (FOL.CInt b)) | b > toInteger sliceLength + 1 -> do
            if (useBounded conf cpreSteps b) then do
              let preLowerGenLoc = state `get` loc
              let decreaseCondBounded bound = (andf [geqT pVar (intConst 1), ltT pVar (intConst bound), t, neg lowerGenTerms]) `impl` preLowerGenLoc
              res2 <- SMT.valid conf $ decreaseCondBounded b
              if res2 then do 
                  lgd conf ["Bound", show (b-1), "worked, use for bounded generalization."]
                  pure $ Just (andf [t, (pVar `leqT` intConst (b-1))], Just $ b-1) -- NOTE: This adds a bound to p, that was not there when using the macro step.
                else do
                  lgd conf ["Bound", show (b-1), "does not work."]
                  pure $ Nothing
            else do
              lgd conf ["Don't try bounded generalization."]
              pure $ Nothing
          _ -> do
            lgd conf ["CE parameter too small. Don't try bounded generalization."]
            pure $ Nothing


    lowerGenTerms = if subset then lowerGenTermsSubset else lowerGenTermsNoSubset
    lowerGenTermsNoSubset = exists [symJ] (andf [geqT pVarJ (intConst 0), ltT pVarJ pVar, setSymbolTo parameterVariable pVarJ t])
    lowerGenTermsSubset = setSymbolTo parameterVariable pVarPrev t
    pVar = ivarT parameterVariable
    pVarPrev = pVar `subT` (intConst 1)
    pVarJ = ivarT symJ
    symJ = "param$$j"
    macroStepsMax = macroStepsGen ms cpreSteps

parameterVariable0 :: Symbol
parameterVariable0 = "param$0"

parameterVariable1 :: Symbol
parameterVariable1 = "param$1"

generalizeGeneralizationMacroSteps :: Config -> MacroSteps -> Int -> Player -> Arena -> Loc -> [Term] -> IO MacroSteps
generalizeGeneralizationMacroSteps conf ms steps player ar loc gens = do
  lgd conf ["Try l2-generalization"]
  let gens' = reverse . take 3 $  gens
  -- lgd conf $ ["Gens considered for generalization:"] ++ map SMTLib.toString gens
  let paramTerms = map (\pt -> setSymbolTo parameterVariable p0 pt) gens'
  genParamTerm <- tryGeneralizeExt conf (extGenTimeOut conf) paramTerms
  case genParamTerm of
    Nothing -> do
      lgd conf ["No l2-generalization found"]
      pure []
    Just genParamTerm' -> do
      let genParamTerm'' = setSymbolTo parameterVariable p1 genParamTerm'
      lgd conf ["Found l2-generalization: ", SMTLib.toString genParamTerm'']
      res <- findMacroSteps conf ms steps player ar loc genParamTerm''
      if null res then 
        pure []
      else do
        lgd conf $ ["L2-generalization found macro steps: "] ++ map showMacroStep res
        pure res
  where
    p0 = ivarT parameterVariable0
    p1 = ivarT parameterVariable1


findMacroSteps :: Config -> MacroSteps -> Int -> Player -> Arena -> Loc -> Term -> IO [MacroStep]
findMacroSteps conf ms steps player ar loc gen2 = do
  let candidates' = filter contains2Params candidates
  validMacroSteps <- mapM (\t -> (,) t <$> checkMacroStep conf ms steps player ar loc t) candidates'
  let validMacroSteps' = filterJust =<< validMacroSteps
  mapM (createMacroStep conf loc) validMacroSteps'
  where
    candidates = case gen2 of
      FOL.Func FOL.FOr ds -> ds
      t -> [t]
    contains2Params t = (parameterVariable0 `elem` FOL.symbols t) && (parameterVariable1 `elem` FOL.symbols t)
    filterJust (t,Just ms) = [(t,ms)]
    filterJust (_t, Nothing) = []

checkMacroStep :: Config -> MacroSteps -> Int -> Player -> Arena -> Loc -> Term -> IO (Maybe [AttrStepType])
checkMacroStep conf _ms steps player ar loc gen2 = do
  let ar' = addConstants [(parameterVariable1, FOL.SInt)] ar
  let st = emptySt ar'
  let stLowerGen = (set st loc lowerGenTerms)
  -- Note: For macro steps we always check using p-1, without testing if it is a subset.
  -- This is sound if the target (stLowerGen) contains no information from later attractor steps, but it might reject some good macro steps.
  -- Code extraction must use the same construction.
  -- Don't nest macro steps, it's unlikely to work without more parameters.
  res <- checkGeneralization conf [] False steps player ar' loc stLowerGen (True, gen2')
  case res of
    Just (_,_,_,tr) -> pure $ Just tr
    _ -> pure Nothing
  where
    gen2' = andf [setSymbolTo parameterVariable0 pVar gen2, geqT p1 (intConst 0)]
    p1 = ivarT parameterVariable1
    lowerGenTerms = setSymbolTo parameterVariable pVarPrev $ gen2'
    pVar = ivarT parameterVariable
    pVarPrev = pVar `subT` (intConst 1)

createMacroStep :: Config -> Loc -> (Term, [AttrStepType]) -> IO MacroStep
createMacroStep conf loc (gen2, stepTrace) = do
  let base = setSymbolTo parameterVariable0 (intConst 0) gen2
  conclusion <- SMT.simplify conf $ exists [parameterVariable0] $ andf [gen2, geqT p0 (intConst 0)]
  pure $ MacroStep {msLoc = loc, msBase = base, msGenTerm=gen2, msConclusion=conclusion, msStepTrace=stepTrace}
  where
    p0 = ivarT parameterVariable0

testMacroStepApplication :: Config -> MacroStep -> (Maybe Symbol) -> (Maybe Integer) -> Term -> IO (Maybe (Term,Term))
testMacroStepApplication conf ms currentParam bound t = case currentParam of 
  Just p -> do
    let pVar = ivarT p
    lgv conf ["CHECK MACRO STEP"]

    let param_range = case bound of
          Just b -> andf [FOL.geqT pVar (intConst 0), FOL.leqT pVar (intConst b)]
          Nothing -> FOL.geqT pVar (intConst 0)
    
    let base_subst = (setSymbolTo parameterVariable1 (FOL.addT [pVar, kVar]) base) 
    let concl_subst = (setSymbolTo parameterVariable1 (FOL.addT [pVar, kVar]) concl)
    
    let base_inc_target = forAll (syms ++ [p]) ((FOL.andf [param_range, base_subst]) `impl` t)
    let ext = exists syms (FOL.andf [concl_subst, FOL.neg t])
    let conc_ext_target = forAll ([p]) (param_range `impl` ext)

    let check =  FOL.andf [FOL.geqT kVar (intConst 0), base_inc_target, conc_ext_target]

    lgv conf ["MACRO STEP ", showMacroStep ms]

    lgv conf ["TARGET ", SMTLib.toString t]

    res <- SMT.satModel conf $ check

    lgv conf ["CHECK MACRO STEP DONE"]

    case res of
      Just m -> do
        let kVal = (FOL.modelToMap m) ! k
        lgv conf ["CONSTANT ", SMTLib.toString kVal]
        lgd conf ["applied macro step in ", show $ msLoc ms]
        pure $ Just $ (applyConcl (FOL.addT [pVar, kVal]), kVal)
      Nothing -> pure Nothing
  Nothing -> do
    let base_subst = (setSymbolTo parameterVariable1 kVar base) 
    let concl_subst = (setSymbolTo parameterVariable1 kVar concl)

    let syms = (Set.toList $ FOL.symbols t `Set.union` FOL.symbols base)
    let base_inc_target = forAll (syms) (base_subst `impl` t)
    let ext = exists syms (FOL.andf [concl_subst, FOL.neg t])

    let check =  FOL.andf [FOL.geqT kVar (intConst 0), base_inc_target, ext]
    res <- SMT.satModel conf check
    case res of
      Just m -> do
        let kVal = (FOL.modelToMap m) ! k
        pure $ Just $ (applyConcl kVal, kVal)
      Nothing -> pure Nothing
  where
    applyConcl inst = (setSymbolTo parameterVariable1 inst concl)
    k = "param$offset$$k"
    kVar = ivarT k
    base = msBase ms
    concl = msConclusion ms
    syms = Set.toList $ FOL.symbols t `Set.union` FOL.symbols base

cpreMacro :: Config -> [MacroStep] -> Player -> Arena -> Loc -> (Maybe Symbol) -> (Maybe Integer) -> SymSt -> IO (Maybe ((Term,Term), MacroStep))
cpreMacro conf macroSteps _player _ar loc currentParam bound st = 
  S.each applicableMacroSteps
    & S.mapMaybeM applyMacroStepTest
    & S.head_
  where
    currentTerm = get st loc
    applicableMacroSteps = filter matchingLoc macroSteps
    matchingLoc = \ms -> msLoc ms == loc
    applyMacroStepTest s = do
      concl <- testMacroStepApplication conf s currentParam bound currentTerm
      pure $ (,) <$> concl <*> pure s

 -- Apply at most one macro step at a time. Should not harm anything, but make tracking easier.

cpreMacroS :: Config -> [MacroStep] -> Player -> Arena -> (Maybe Symbol) -> (Maybe Integer) -> SymSt -> IO (Maybe (SymSt, Term, MacroStep))
cpreMacroS conf macroSteps player ar currentParam bound st = do
  ms' <- S.each locs
           & S.mapMaybeM (\l -> cpreMacro conf macroSteps player ar l currentParam bound st)
           & S.head_
  pure $ macroStepToSymSt <$> ms'
  where
    macroStepToSymSt ((t,kVal),ms) = (SymSt.symSt (locations ar) (\l' -> if msLoc ms == l' then t else FOL.false), kVal, ms)
    locs = Set.toList $ locations ar


tryGeneralizeExt :: Config -> Int -> [Term] -> IO (Maybe Term)
tryGeneralizeExt conf to terms
  | all FOL.ufFree terms = do
      let query = SMTLib.toMultiQuery terms
      let bindings = FOL.bindings (FOL.andf (terms ++ [ivarT "param$$" `geqT` intConst 0] ))
      callExtGeneralizer conf to query $ \res ->
        case SMTLib.parseSimplifierRes (bindings !?) res of
          Right res -> Just res
          _ -> Nothing
  | otherwise = pure Nothing

callExtGeneralizer :: Config -> Int -> String -> (String -> Maybe a) -> IO (Maybe a)
callExtGeneralizer conf to query parse = do
  lgv conf ["External generalizer running"]
  lgv conf ["External generalizer query:", query]
  (_, res, _) <- readProcessWithExitCode (extGenScript conf) [show to, ""] query
  
  lgv conf ["External generalizer terminated with", firstLine res]
  lgv conf ["External generalizer result:", res]
  pure $ parse res


---------------------------------------------------------------------------------------------------
-- Heuristics
---------------------------------------------------------------------------------------------------

canGen :: Arena -> Loc -> Bool
canGen arena l = arena `cyclicIn` l

-- | How long a slice should be
sliceLength :: Int
sliceLength = 3

cpreStepsBound :: Int
cpreStepsBound = 6

cpreStepsGen :: Int -> Int -> Int
cpreStepsGen _oldCpre l =
  min cpreStepsBound (l `div` 2)
--  min cpreStepsBound $ max (l `div` 3) oldCpre

macroStepsGen :: [MacroStep] -> Int -> Int
macroStepsGen storedMacroSteps _cpreSteps =
  length storedMacroSteps

skips :: Int -> Int
skips l | l <= 4 = 0
        | l <= 10 = 1
        | otherwise = 2

useBounded :: Config -> Int -> Integer -> Bool
useBounded _conf _cpreSteps _bound = True --((cpreSteps <= 2) || bound >= 10)