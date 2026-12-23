---------------------------------------------------------------------------------------------------
-- |
-- Module      : Issy.Solver.Attractor
-- Description : Attractor computation
-- Copyright   : (c) Philippe Heim, 2026
-- License     : The Unlicense
--
-- This module implements the main symbolic attractor computation. This attractor
-- computation is used on the "top-level", i.e. not within acceleration procedure.
-- However, it might call those accleration procedures.
---------------------------------------------------------------------------------------------------
{-# LANGUAGE Safe #-}
{-# LANGUAGE LambdaCase #-}

---------------------------------------------------------------------------------------------------
module Issy.Solver.Attractor
  ( SolSt
  , stats
  , emptySolSt
  , StopCheck
  , noCheck
  , attractor
  , attractorEx
  ) where

---------------------------------------------------------------------------------------------------
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Issy.Prelude

import Issy.Config (accelerate, enforcementSummaries, generateProgram, generalize, generalizeL2)
import qualified Issy.Games.SymbolicState as SymSt
import qualified Issy.Logic.FOL as FOL
import qualified Issy.Logic.SMT as SMT
import qualified Issy.Printers.SMTLib as SMTLib (toString)
import Issy.Solver.Acceleration (accelReach, canAccel)
import Issy.Solver.EnforcementSummaries (EnfSt, trySummary)
import qualified Issy.Solver.EnforcementSummaries as EnfSum
import Issy.Solver.GameInterface
import Issy.Solver.Synthesis (SyBo)
import qualified Issy.Solver.Synthesis as Synt
import Issy.Statistics (Stats)
import qualified Issy.Statistics as Stats
import Issy.Utils.Extra (ifM, justOn, orM)
import Issy.Utils.OpenList (OpenList)
import qualified Issy.Utils.OpenList as OL
import Issy.Solver.Generalization (generalizeAttractorSteps, generalizeGeneralizationMacroSteps, canGen, cpreStepsGen, skips, MacroStep, AttrStepType(..))

---------------------------------------------------------------------------------------------------
-- The top level interface
---------------------------------------------------------------------------------------------------
-- | An abstract solver state to keep statistics a maybe enforcement summaires over multiple
-- attractor computations.
data SolSt = SolSt
  { stats :: Stats
   -- ^ Extract the collected statistics from a solver state.
  , enfst :: EnfSt
   -- ^ State to collect enforement summaries.
  }

-- | Create an intial/empty solver state from a given set of already present statitics.
emptySolSt :: Stats -> SolSt
emptySolSt stats = SolSt {stats = stats, enfst = EnfSum.empty}

-- | Optional check to let an attactor computation terminate early. This is used
-- to check if, for example, the inital state is already covered by some attractor set.
-- The computation shold stop is after updating a location the given function evaluates
-- to 'True' given the attraction set.
type StopCheck = Maybe (Loc -> SymSt -> IO Bool)

-- | A named shortcut for 'Nothing' indicating that early stopping is not checked.
noCheck :: StopCheck
noCheck = Nothing

-- | Compute the attractor for a given player, arena, and symbolic state.
attractor :: Config -> SolSt -> Player -> Arena -> StopCheck -> SymSt -> IO (SymSt, SolSt)
attractor cfg solst player arena stopCheck target = do
  cfg <- pure $ setName "Attr" $ cfg {generateProgram = False}
  (res, solst, _) <- attractorFull cfg solst player arena stopCheck target
  pure (res, solst)

-- | Compute the attractor for a given player, arena, and symbolic state and do
-- program extraction if indicated in the configuration.
attractorEx :: Config -> SolSt -> Player -> Arena -> StopCheck -> SymSt -> IO (SymSt, SolSt, SyBo)
attractorEx cfg solst player arena stopCheck target = do
  cfg <-
    pure
      $ if generateProgram cfg
          then setName "AttrE" cfg
          else setName "Attr" cfg
  attractorFull cfg solst player arena stopCheck target

attractorFull :: Config -> SolSt -> Player -> Arena -> StopCheck -> SymSt -> IO (SymSt, SolSt, SyBo)
attractorFull cfg solst player arena stopCheck =
  attrState cfg solst stopCheck Nothing player arena >=> fullAttr cfg >=> attrResult cfg

---------------------------------------------------------------------------------------------------
-- Attractors are computed as chaotic fixpoints
---------------------------------------------------------------------------------------------------
class FixPointSt a where
  open :: a -> Maybe (Loc, a)
  addOpen :: Set Loc -> a -> a
  markVisit :: Loc -> a -> a
  doStop :: Loc -> a -> IO Bool
  visitCnt :: Loc -> a -> Int

attrFP :: FixPointSt a => (a -> Loc -> IO a) -> a -> IO a
attrFP step ast =
  case open ast of
    Nothing -> pure ast
    Just (loc, ast) -> do
      ast <- pure $ markVisit loc ast
      ifM (doStop loc ast) (pure ast) $ attrFP step =<< step ast loc

---------------------------------------------------------------------------------------------------
-- Attractors need at least the enforcable predecessors
---------------------------------------------------------------------------------------------------
class FixPointSt a =>
      AttrSt a
  where
  arena :: a -> Arena
  player :: a -> Player
  reach :: a -> SymSt
  prog :: a -> SyBo
  setIn :: Loc -> Term -> a -> a
  setProg :: SyBo -> a -> a

enforce :: AttrSt a => Config -> a -> Loc -> IO (Maybe a)
enforce conf ast l = do
  let old = reach ast `get` l
  lgd conf ["Step in", locName (arena ast) l, "with", SMTLib.toString old]
  let cpreStep = cpre (player ast) (arena ast) (reach ast) l
  new <- SMT.simplifyStrong conf $ FOL.orf [cpreStep, old]
  lgd conf ["Compute new", SMTLib.toString new]
  changed <- fmap not $ SMT.valid conf $ new `FOL.impl` old
  lgd conf ["which has changed?", show changed]
  pure
    $ justOn changed
    $ addOpen (preds (arena ast) l)
    $ setIn l new
    $ setProg (Synt.enforceTo l cpreStep (reach ast) (prog ast)) ast -- only store proper step in SyBo

---------------------------------------------------------------------------------------------------
-- Attractors can be accelerated
---------------------------------------------------------------------------------------------------
class AttrSt a =>
      AccAttrSt a
  where
  markAccelTry :: Loc -> a -> a
  markAccelSuc :: Loc -> a -> a
  doAccel :: Loc -> a -> Bool
  markEnforcementChange :: Loc -> a -> a 
  reachAccel :: Loc -> a -> SymSt
  reachAccelNum :: Loc -> a -> Int

accel :: AccAttrSt a => Config -> a -> Loc -> IO (Maybe a)
accel conf ast l = do
  let tries = reachAccelNum l ast
  lg conf ["Try acceleration in", locName (arena ast) l, "(", show tries, "times)"]
  (acc, progSub) <- accelReach conf tries (player ast) (arena ast) l (reachAccel l ast)
  lg conf ["Accleration formula", SMTLib.toString acc]
  res <- SMT.simplifyStrong conf $ FOL.orf [get (reach ast) l, acc]
  succ <- not <$> SMT.valid conf (res `FOL.impl` get (reach ast) l)
  lg conf ["Accelerated:", show succ]
  pure
    $ justOn succ
    $ addOpen (preds (arena ast) l)
    $ setIn l res
    $ setProg (Synt.callOn l acc progSub (prog ast))
    $ markAccelSuc l ast

tryAccel :: AccAttrSt a => Config -> a -> Loc -> IO a
tryAccel conf ast l = markAccelTry l . fromMaybe ast <$> accel conf ast l

accelAttr :: AccAttrSt a => Config -> a -> IO a
accelAttr = attrFP . accelStep

accelStep :: AccAttrSt a => Config -> a -> Loc -> IO a
accelStep conf ast loc = do
  mast <- fmap (markEnforcementChange loc) <$> enforce conf ast loc
  case mast of
    Nothing -> pure ast
    Just ast
      | accelerate conf && canAccel (arena ast) loc && doAccel loc ast -> tryAccel conf ast loc
      | otherwise -> pure ast

accelAttractor :: Maybe Int -> Config -> Player -> Arena -> SymSt -> IO (SymSt, SyBo)
accelAttractor limit conf player arena reach =
  attrState conf (emptySolSt (Stats.emptyStats conf)) Nothing limit player arena reach
    >>= accelAttr conf
    >>= attrResult conf <&> (\(reach, _, prog) -> (reach, prog))

---------------------------------------------------------------------------------------------------
-- Attractors can addtionally have enforcement summaries
---------------------------------------------------------------------------------------------------
class AccAttrSt a =>
      AccSumAttrSt a
  where
  getEnfst :: a -> EnfSt
  setEnfst :: EnfSt -> a -> a
  markSumApp :: Loc -> a -> a

accelSum :: AccSumAttrSt a => Config -> a -> Loc -> IO (a, Bool)
accelSum conf ast l = do
  (enfstRes, msum) <-
    trySummary
      conf
      (accelAttractor sumSteps)
      (player ast)
      (arena ast)
      l
      (getEnfst ast)
      (reachAccel l ast)
  ast <- pure $ setEnfst enfstRes ast
  case msum of
    Nothing -> pure (ast, False) -- Summary was not found and could not be computed either
    Just (sum, subProg) -> do
      extended <- SMT.sat conf $ FOL.andf [sum, FOL.neg (get (reach ast) l)]
      if extended
        then do
          new <- SMT.simplifyStrong conf $ FOL.orf [get (reach ast) l, sum]
          ast <-
            pure $ markSumApp l $ setProg (Synt.callOn l sum subProg (prog ast)) $ setIn l new ast
          pure (ast, True)
        else pure (ast, False)


---------------------------------------------------------------------------------------------------
-- Attractors can be generalized
---------------------------------------------------------------------------------------------------
class AttrSt a =>
      GenAttrSt a
  where
  markGenTry :: Loc -> a -> a
  markGenSuc :: Loc -> a -> a
  stepHistory :: Loc -> a -> [SymSt]
  genHistory :: Loc -> a -> [Term]
  genStHistory :: Loc -> a -> [SymSt]
  setGenCpreSteps :: Loc -> Int -> a -> a
  getGenCpreSteps :: Loc -> a -> Int
  doGen :: Loc -> a -> Bool
  addGenToHistory :: Loc -> Term -> a -> a
  macroSteps :: a -> [MacroStep]
  addMacroSteps ::[MacroStep] -> a -> a


generalization :: GenAttrSt a => Config -> a -> Loc -> IO (Maybe a)
generalization conf ast l = do
  conf <- pure $ setName "Gen-L1" conf
  lg conf ["Try generalization in", locName (arena ast) l]
  let hist = stepHistory l ast
  let histLen = length hist
  let genHist = genHistory l ast
  let genHistLen = length genHist
  let cpreSteps = cpreStepsGen (getGenCpreSteps l ast) histLen
  let maxSkips = skips histLen
  gens <- generalizeAttractorSteps conf (macroSteps ast) cpreSteps maxSkips (player ast) (arena ast) l (reach ast) hist
  case gens of
    [] -> pure Nothing
    [(new, _bound, _sub, g, stepsTrace)] -> if not (generalizeL2 conf) || genHistLen < 2 then do
        lg conf ["Generalization successfull."]
        lgd conf ["Adding term:", SMTLib.toString new]
        pure . Just
          $ addOpen (preds (arena ast) l)
          $ setIn l new
          $ setGenCpreSteps l (maximum $ map (\(_,_,_,_,tr)->cntCpreSteps tr) gens)
          $ addAllProgs gens
          $ addGenToHistory l g
          $ markGenSuc l ast
      else do
        lg conf ["Generalization successfull."]
        lgd conf ["Adding term:", SMTLib.toString new]
        conf <- pure $ setName "Gen-L2" conf
        let cpreStepsInLastGen = cntCpreSteps stepsTrace
        newMacroSteps <- generalizeGeneralizationMacroSteps conf (macroSteps ast) cpreStepsInLastGen (player ast) (arena ast) l (g:genHist)
        let ast' = addOpen (preds (arena ast) l)
                  $ setIn l new
                  $ setGenCpreSteps l (maximum $ map (\(_,_,_,_,tr)->cntCpreSteps tr) gens)
                  $ addAllProgs gens
                  $ addGenToHistory l g
                  $ addMacroSteps newMacroSteps
                  $ markGenSuc l ast
        if length newMacroSteps > 0 then do
          lg conf ["Found", show . length $ newMacroSteps, "macro-steps."]
          pure $ Just ast'
        else
          pure $ Just ast'

    gs -> do
      new <- SMT.simplifyStrong conf $ FOL.orf $ [get (reach ast) l] ++ map (\(x,_,_,_,_)->x) gs
      lg conf ["Generalization successfull."]
      lgd conf ["Adding term:", SMTLib.toString new]
      pure . Just
        $ addOpen (preds (arena ast) l)
        $ setIn l new
        $ setGenCpreSteps l (maximum $ map (\(_,_,_,_,tr)->cntCpreSteps tr) gens)
        $ addAllProgs gens
        $ markGenSuc l ast
  where
    addAllProgs gens ast = let
      addProg a (t,bound,sub, genT, stepsTrace) = setProg (Synt.enforceGenTo l t (reach ast) bound sub genT stepsTrace (prog ast)) a
      in foldl' addProg ast gens
    cntCpreSteps = length . filter (\case ASCPreS _ -> True; _ -> False)


tryGeneralization :: GenAttrSt a => Config -> a -> Loc -> IO a
tryGeneralization conf ast loc = markGenTry loc . fromMaybe ast <$> generalization conf ast loc

fullAttr :: (AccSumAttrSt a, GenAttrSt a) => Config -> a -> IO a
fullAttr = attrFP . fullStep

fullStep :: (AccSumAttrSt a, GenAttrSt a) => Config -> a -> Loc -> IO a
fullStep conf ast loc = do
  mast <- fmap (markEnforcementChange loc) <$> enforce conf ast loc
  case mast of
    Nothing -> pure ast
    Just ast
      | generalize conf && canGen (arena ast) loc && doGen loc ast -> 
        tryGeneralization conf ast loc
      | accelerate conf && canAccel (arena ast) loc && doAccel loc ast ->
        if enforcementSummaries conf
          then do
            (ast, succ) <- accelSum conf ast loc
            if succ
              then pure ast
              else tryAccel conf ast loc
          else tryAccel conf ast loc
      | otherwise -> pure ast

---------------------------------------------------------------------------------------------------
-- The concrete attractor state(s)
---------------------------------------------------------------------------------------------------
data AttrState = AttrState
  { stArena :: Arena
  , stPlayer :: Player
  , stReach :: SymSt
  , stProg :: SyBo
  , stOpen :: OpenList Loc
  , vsCnt :: VisitCounter
  , stStats :: Stats
  , stEnfst :: EnfSt
  , stopCheck :: StopCheck
  , visitLimit :: Maybe Int
  , history :: Map Loc [SymSt]
  , accelsIn :: Map Loc Int
  , stStepHistory :: Map Loc [SymSt]
  , stGenHistory :: Map Loc [Term]
  , stGenStHistory :: Map Loc [SymSt]
  , genCpreSteps :: Map Loc Int
  , genMacroSteps :: [MacroStep]
  }

instance FixPointSt AttrState where
  open ast = second (\ol -> ast {stOpen = ol}) <$> OL.pop (stOpen ast)
  addOpen locs ast = ast {stOpen = OL.push locs (stOpen ast)}
  doStop loc ast =
    let reachedTarget =
          case stopCheck ast of
            Nothing -> pure False
            Just check -> check loc $ reach ast
        reachedVistitLimit = pure $ maybe False (totalVisits (vsCnt ast) >=) (visitLimit ast)
     in reachedVistitLimit `orM` reachedTarget
  markVisit loc ast = ast {vsCnt = visit loc (vsCnt ast)}
  visitCnt loc = visits loc . vsCnt -- REMAKR previous herusitc had old /= FOL.false addionally

instance AttrSt AttrState where
  arena = stArena
  player = stPlayer
  reach = stReach
  prog = stProg
  setIn loc term ast = ast {stReach = set (stReach ast) loc term}
  setProg prog ast = ast {stProg = prog}

instance AccAttrSt AttrState where
  markAccelTry loc ast =
    ast
      { stStats = Stats.statCnt "Acceleration Attempts" (stStats ast)
      , accelsIn = Map.insertWith (+) loc 1 (accelsIn ast)
      }
  markAccelSuc loc ast =
    ast 
      { stStats = Stats.statCnt "Acceleration Success" (stStats ast)
      , stStepHistory = Map.insert loc [] (stStepHistory ast)
      }
  doAccel loc = visits2accel . visitCnt loc
  markEnforcementChange loc ast =
    let ast' = 
          case history ast !? loc of
            Nothing -> ast {history = Map.insert loc [reach ast] (history ast)}
                  -- This could turn sour for longer running times!!
                  -- Both in terms of time and memory efficency!
            Just hist -> ast {history = Map.insert loc (hist ++ [reach ast]) (history ast)}
    in case stStepHistory ast' !? loc of
        Nothing -> ast' {stStepHistory = Map.insert loc [reach ast'] (stStepHistory ast')}
        Just stepHist -> ast' {stStepHistory = Map.insert loc (reach ast' : stepHist) (stStepHistory ast')}
  reachAccel _ = reach
  reachAccelNum loc ast = Map.findWithDefault 0 loc (accelsIn ast)

instance AccSumAttrSt AttrState where
  getEnfst = stEnfst
  setEnfst enfst ast = ast {stEnfst = enfst}
  markSumApp _ ast = ast {stStats = Stats.statCnt "Summary Applications" (stStats ast)}

instance GenAttrSt AttrState where
  markGenTry _ ast = ast {stStats = Stats.statCnt "Generalization Attempts" (stStats ast)}
  markGenSuc loc ast = 
    ast 
      { stStats = Stats.statCnt "Generalization Success" (stStats ast)
      , stStepHistory = Map.insert loc [] (stStepHistory ast)
      }
  stepHistory loc ast = Map.findWithDefault [] loc $ stStepHistory ast
  genHistory loc ast = Map.findWithDefault [] loc $ stGenHistory ast
  genStHistory loc ast = Map.findWithDefault [] loc $ stGenStHistory ast
  doGen loc ast = 
    case stStepHistory ast !? loc of
      Nothing -> False
      Just hist -> histLen2gen . length $ hist
  setGenCpreSteps loc s ast = 
    ast { genCpreSteps = Map.insert loc s (genCpreSteps ast) }
  getGenCpreSteps loc ast = 
     fromMaybe 1 $ (genCpreSteps ast) !? loc

  addGenToHistory loc gen ast = 
    let ast' =
          case stGenHistory ast !? loc of
            Nothing -> ast {stGenHistory = Map.insert loc [gen] (stGenHistory ast)}
            Just genHist -> ast {stGenHistory = Map.insert loc (gen : genHist) (stGenHistory ast)}
    in case stGenStHistory ast !? loc of
        Nothing -> ast' {stGenStHistory = Map.insert loc [reach ast'] (stGenStHistory ast')}
        Just genStHist -> ast' {stGenStHistory = Map.insert loc (reach ast' : genStHist) (stGenStHistory ast')}

  macroSteps ast = genMacroSteps ast

  addMacroSteps ms ast = ast {genMacroSteps = ms ++ (genMacroSteps ast)}
  

attrState :: Config -> SolSt -> StopCheck -> Maybe Int -> Player -> Arena -> SymSt -> IO AttrState
attrState conf solst stopCheck visitLimit player arena reach = do
  satLocs <- Set.fromList . map fst <$> filterM (SMT.sat conf . snd) (SymSt.toList reach)
  lg conf ["Attractor for", show player, "from", strLocs satLocs, "to reach", strStA reach]
  let prog = Synt.returnOn reach $ Synt.normSyBo conf arena
  pure
    $ AttrState
        { stArena = arena
        , stPlayer = player
        , stReach = reach
        , stProg = prog
        , stOpen = OL.fromSet (predSet arena satLocs)
        , vsCnt = noVisits arena
        , stStats = stats solst
        , stEnfst = enfst solst
        , stopCheck = stopCheck
        , visitLimit = visitLimit
        , history = Map.empty
        , accelsIn = Map.empty
        , stStepHistory = Map.empty
        , stGenHistory = Map.empty
        , stGenStHistory = Map.empty
        , genCpreSteps = Map.empty
        , genMacroSteps = []
        }
  where
    strLocs = strS (locName arena)
    strStA = strSt arena

attrResult :: Config -> AttrState -> IO (SymSt, SolSt, SyBo)
attrResult conf ast = do
  lg conf ["Result", strSt (arena ast) (reach ast)]
  pure (stReach ast, SolSt {enfst = stEnfst ast, stats = stStats ast}, stProg ast)

---------------------------------------------------------------------------------------------------
-- Heuristics
---------------------------------------------------------------------------------------------------
accelerationDist :: Int
accelerationDist = 4

sumSteps :: Maybe Int
sumSteps = Just $ accelerationDist * 3

visits2accel :: Int -> Bool
visits2accel k = (k == 1) || (k == 4) || k==6 || k==8 || k==10 || (k>=16 && k `mod` accelerationDist == 0)

generalizationDist :: Int
generalizationDist = 4

histLen2gen :: Int -> Bool
histLen2gen l = (l >= 3 && l <= 5) || l==7 || l==9 || (l >= 12 && l `mod` generalizationDist == 0)

---------------------------------------------------------------------------------------------------
