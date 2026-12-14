{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeApplications #-}

module Termination.DPStatic.Solver where

import qualified Language.Hasmtlib as SMT
import qualified Data.Map.Strict as M
import qualified Data.Set as Set
import Utils.Type
import Typ.Ops
import Term.Ops
import Typ.Type
import Term.Type
import Utils.SMT (SMTSolver(Solver),z3,cvc5,yices, Constraint, IntExpr, smtVarMap)
import Equation.Type
import Utils.FreshMonad (MonadFresh, freshVar)
import Control.Monad (forM, forM_)
import Control.Monad.State (evalState)
import Data.Graph (SCC(..), stronglyConnComp)
import Data.List.NonEmpty (toList)
import Data.List (find)
import Data.Maybe
import Termination.AFP.Solver
import qualified Termination.StarCPO.Type as CPO
import Termination.StarCPO.Ordering
import qualified Termination.StarCPO.Solver as SCPOSolver
import qualified Termination.NCPO.Type as NCPOType
import qualified Termination.NCPO.Ordering as NCPOOrdering
import qualified Termination.NCPO.Solver as NCPOSolver
import Prettyprinter



data Candidate = Candidate {term :: Term, condition :: [(Head,Int)]} deriving (Ord, Eq, Show)
data SDP = SDP {number :: Int, rule :: Equation, sdpCondition :: [(Head,Int)]} deriving (Eq, Show)

instance Pretty SDP where
  pretty SDP{number = n, rule = r, sdpCondition = c} =
    brackets (pretty n) <+> pretty (lhs r) <+> "=>" <+> pretty (rhs r)
      <+> prettyCond c
    where
      prettyCond [] = emptyDoc
      prettyCond cs = braces (hsep (punctuate "," [ pretty h <> ":" <> pretty i | (h, i) <- cs ]))

data MFlag = Minimal | Arbitrary | Computable ES deriving (Show, Eq)
data FFlag = Formative | All deriving (Show, Eq)

data DPProblem = DPProblem {dprules :: [SDP], rules :: ES, mflag :: MFlag, fflag :: FFlag} deriving (Show, Eq)

data ProcResult
  = No
  | Problems [DPProblem]

data ProcStep
  = DGStep      [[Int]]
  | SubtermStep [Int] [Int] (M.Map Head Int)
  | RTStep      [Int] [Int] NCPOType.CPOSolutionFilter
  | LoopStep    Int

data DPProof = DPProof
  { afpSortPrec :: M.Map Id Integer
  , allDPs      :: [SDP]
  , allRules    :: ES
  , steps       :: [ProcStep]
  }

data DPRes = DPRes { status :: Maybe Bool, proof :: Maybe DPProof }

definedSymbols :: ES -> Set.Set Head
definedSymbols es  = Set.fromList $ map (\eq -> hd $ lhs eq) es

allHeadSymbols :: ES -> Set.Set Head
allHeadSymbols es = Set.fromList $ concatMap (\Equation{lhs = l, rhs = r} -> [hd $ l, hd $ r]) es

buildMinarMap :: ES -> M.Map Head Int
buildMinarMap es = M.fromList 
    [ (hd leftSide, length (sp leftSide)) | eq <- es, let leftSide = lhs eq ]

buildMinarMapAll :: ES -> M.Map Head Int
buildMinarMapAll es = M.fromList 
    [ (hd side, length (sp side)) | let sides = concatMap (\Equation{lhs = l, rhs = r} -> [l,r]) es, side <- sides]

stripArgs :: Int -> Typ -> Typ
stripArgs n (Typ as b) = Typ (drop n as) b

candidates :: Term -> [(Head,Int)] -> M.Map Head Int -> Set.Set Head -> [Candidate]
candidates term@(Term{nlams = n}) args minarMap definedSymbols
 | n > 0 = candidates (term{nlams = 0, typ = stripArgs n (typ term)}) args minarMap definedSymbols
 | (hd term) `Set.member` definedSymbols = 
      let 
          k = M.findWithDefault 0 (hd term) minarMap 
          truncatedSpine = take k (sp term)
          truncatedTerm = term{sp = truncatedSpine}
      in (Candidate truncatedTerm args) : concatMap (\x -> candidates x args minarMap definedSymbols) (sp term)
 | sp term == [] = []
 | isFV (hd term) = concat [candidates t ((hd term,i):args) minarMap definedSymbols |  (i,t) <- zip [1..] (sp term)]
 | otherwise = concatMap (\x -> candidates x args minarMap definedSymbols) (sp term)


metafyGo :: MonadFresh m => Int -> M.Map Int Var -> Term -> m (Term, M.Map Int Var)
metafyGo n seen term@(Term { nlams = i, hd = DB m, sp = spine })
  | m >= n + i = do
      let key = m - (n + i)
      case M.lookup key seen of
        Just v -> do
          (spine', seen') <- goSpine (n + i) seen spine
          pure (term { hd = FV v, sp = spine' }, seen')
        Nothing -> do
          v <- freshVar
          let seen1 = M.insert key v seen
          (spine', seen') <- goSpine (n + i) seen1 spine
          pure (term { hd = FV v, sp = spine' }, seen')
  | otherwise = do
      (spine', seen') <- goSpine (n + i) seen spine
      pure (term { sp = spine' }, seen')
metafyGo n seen term@(Term { nlams = i, sp = spine }) = do
  (spine', seen') <- goSpine (n + i) seen spine
  pure (term { sp = spine' }, seen')

goSpine:: MonadFresh m => Int -> M.Map Int Var -> [Term] -> m ([Term], M.Map Int Var)
goSpine _ seen [] = pure ([], seen)
goSpine n seen (t : ts) = do
  (t', seen')   <- metafyGo n seen t
  (ts', seen'') <- goSpine n seen' ts
  pure (t' : ts', seen'')

metafy :: MonadFresh m => Term -> m Term
metafy term = fst <$> metafyGo 0 M.empty term

addSharp :: Head -> Head
addSharp (F (Id t)) = F (Id (t <> "#"))

staticDependencyPairs :: MonadFresh m => ES -> m [SDP]
staticDependencyPairs es = fmap (zipWith (\i d -> d { number = i }) [1..] . concat) $ forM [ e | e@Equation{isRule = b} <- es, b] $ \Equation{lhs = l, rhs = r} -> do
  let cs = candidates r [] minarMap definedS
  forM cs $ \Candidate{term = p, condition = c} -> do
    let lSharp = l { hd = addSharp (hd l) }
    let pSharp = p { hd = addSharp (hd p) }
    rhs' <- metafy pSharp
    pure SDP {rule = Equation { lhs = lSharp, rhs = rhs', isRule = True }, sdpCondition =  c}
 where minarMap = buildMinarMap es
       definedS = definedSymbols es

runStaticDependencyPairs :: ES -> [SDP]
runStaticDependencyPairs es = evalState (staticDependencyPairs es) 0

buildEdges :: [SDP] -> [(SDP, Int, [Int])]
buildEdges sdps = [ (s, i, targets s) | (s, i) <- zip sdps [0..] ]
  where
    targets s1 = [ j | (s2, j) <- zip sdps [0..], hasEdge s1 s2 ]
    hasEdge s1 s2 = hd (rhs (rule s1)) == hd (lhs (rule s2))

sccs :: [SDP] -> [SCC SDP]
sccs sdps = stronglyConnComp (buildEdges sdps)


nonTrivialSCCs :: [SDP] -> [[SDP]]
nonTrivialSCCs sdps =
  [ ns | scc <- sccs, Just ns <- [nonTrivial scc] ]
 where
  edges = buildEdges sdps
  sccs  = stronglyConnComp edges
  nonTrivial (NECyclicSCC ns) = Just (toList ns)
  nonTrivial (AcyclicSCC _)   = Nothing


dependencyGraphProcessor :: DPProblem -> ProcResult
dependencyGraphProcessor prob@(DPProblem{dprules = dp}) = Problems [ prob{dprules = cycle}| cycle <- nonTrivialSCCs dp]

---------------------------------------------
runProcessors :: ES -> SMTSolver -> [Sort] -> FunTypMap -> IO DPRes
runProcessors es s allSorts fTyM = do
  mPrec <- findSortOrdering s allSorts es
  case mPrec of
    Nothing   -> return (DPRes {status = Nothing, proof = Nothing})
    Just prec -> do
      let sdp = runStaticDependencyPairs es
      let dpProblem =  DPProblem{dprules = sdp, rules = es, mflag = (Computable es), fflag = Formative}
      let Problems cycles = dependencyGraphProcessor dpProblem
      let dgStep = DGStep (map (map number . dprules) cycles)
      let mkProof sts = Just DPProof { afpSortPrec = prec, allDPs = sdp, allRules = es, steps = dgStep : sts }
      case findTrivialLoop cycles of
        Just d  -> return DPRes { status = Just False, proof = mkProof [LoopStep d] }
        Nothing
          | null cycles -> return DPRes { status = Just True, proof = mkProof [] }
          | otherwise   -> do
              (flag, sts) <- processorLoop cycles s allSorts prec fTyM []
              return DPRes { status = flag
                           , proof  = if flag == Nothing then Nothing else mkProof sts }

processorLoop :: [DPProblem] -> SMTSolver -> [Sort] -> M.Map Id Integer -> FunTypMap -> [ProcStep] -> IO (Maybe Bool, [ProcStep])
processorLoop dpps s allSorts prec fTyM sts = do
  results1 <- forM dpps $ \dpp -> computableSubtermProcessor s dpp allSorts prec
  let (computed, steps) = unzip results1
  results2 <- forM computed $ \dpp -> reductionTripleNCPOProcessorFilter dpp s allSorts fTyM (length $ dprules dpp) prec
  let (computed2, steps2) = unzip results2
  let resplit = [ p { dprules = c } | p <- computed2, c <- nonTrivialSCCs (dprules p) ]
  let size ps = sum (map (length . dprules) ps)
  let roundSteps = catMaybes (steps ++ steps2)
  let dgStep = DGStep (map (map number . dprules) resplit)
  if null resplit then return (Just True, sts ++ roundSteps ++ [dgStep])
  else if size resplit >= size dpps then return (Nothing, [])
  else processorLoop resplit s allSorts prec fTyM (sts ++ roundSteps ++ [dgStep])

findTrivialLoop :: [DPProblem] -> Maybe Int
findTrivialLoop dpps =
  number <$> find (\SDP{rule = r} -> lhs r == rhs r) (concatMap dprules dpps)


computableSubtermProcessor :: SMTSolver -> DPProblem -> [Sort] -> M.Map Id Integer -> IO (DPProblem, Maybe ProcStep)
computableSubtermProcessor s prob@(DPProblem{dprules = dp, rules = rs}) allSorts prec = do
  (computedSDPs, step) <- maximizeSolvedConstraints s rs (length dp) dp allSorts prec
  return (prob{dprules = computedSDPs}, step)

maximizeSolvedConstraints :: SMTSolver -> ES -> Int -> [SDP] -> [Sort] -> M.Map Id Integer -> IO ([SDP], Maybe ProcStep)
maximizeSolvedConstraints _ _ 0 sdps _ _ = return (sdps, Nothing)
maximizeSolvedConstraints solver@(Solver _ s _) rs k sdps allSorts prec = do
  (res, model) <- SMT.solveWith (SMT.solver s) $ do
    let dpRules = [r | SDP{rule = r} <- sdps]
    let headSymbols = Set.toList $ allHeadSymbols dpRules
    let minarMap = buildMinarMapAll dpRules
    sortPrecedence <- smtVarMap @SMT.IntSort allSorts
    forM_ (M.toList prec) $ \(so, v) ->
      SMT.assert (sortPrecedence M.! so SMT.=== fromInteger v)
    let env = AFPInfo { sPrec = sortPrecedence }
    mapM_ (SMT.assert . afpRule env) rs
    nuVars <- smtVarMap @SMT.BoolSort [ (f, i) | f <- headSymbols, i <- [0 .. (minarMap M.! f) - 1]]
    forM_ headSymbols $ \f -> SMT.assert (exactlyOne [ nuVars M.! (f, i) | i <- [0 .. (minarMap M.! f) - 1] ])
    flags <- forM sdps $ \SDP{rule = r} -> do
      b <- SMT.var @SMT.BoolSort
      SMT.assert (b SMT.==> projectionConstraint nuVars env (lhs r) (rhs r))
      SMT.assert (SMT.not b SMT.==> projectionConstraintEqual nuVars env (lhs r) (rhs r))
      return b

    SMT.assert (sum [ SMT.ite b (1 :: IntExpr) 0 | b <- flags ] SMT.>=? fromIntegral k)
    return (flags, nuVars)

  case (res, model) of
    (SMT.Sat, Just (bs, nu)) -> 
      let proj = M.fromList [ (f, i) | ((f, i), True) <- M.toList nu ]
      in return ([ dp | (dp, False) <- zip sdps bs ], Just (SubtermStep [i | SDP {number = i} <- sdps] [ i | (SDP {number = i}, True) <- zip sdps bs ] proj))
    _                  -> maximizeSolvedConstraints solver rs (k - 1) sdps allSorts prec


projectionConstraint :: M.Map (Head, Int) BoolExpr -> AFPInfo -> Term -> Term -> Constraint
projectionConstraint pMap env s t = SMT.and [((pMap M.! (hd s,i)) SMT.&& (pMap M.! (hd t, j))) SMT.==> computableSubtermConstraint env (sp s !! i) (sp t !! j) | 
  i <- [0 .. (length $ sp s) - 1], j <- [0 .. (length $ sp t) - 1]]

projectionConstraintEqual :: M.Map (Head, Int) BoolExpr -> AFPInfo -> Term -> Term -> Constraint
projectionConstraintEqual pMap env s t = SMT.and [((pMap M.! (hd s,i)) SMT.&& (pMap M.! (hd t, j))) SMT.==> SMT.bool (sp s !! i == sp t !! j) | 
  i <- [0 .. (length $ sp s) - 1], j <- [0 .. (length $ sp t) - 1]]

computableSubtermConstraint :: AFPInfo -> Term -> Term -> Constraint
computableSubtermConstraint env s t
  | s == t    = SMT.false
  | not (sort (typ s) && sort (typ t)) = SMT.false
  | otherwise = accessibleArguments env s t SMT.|| matchesViaMetaVarSMT env s t


matchesViaMetaVarSMT :: AFPInfo -> Term -> Term -> Constraint
matchesViaMetaVarSMT env s t = case hd t of 
 FV z -> accessibleMetaVarOccurrence env s z
 _ -> SMT.false
 

accessibleMetaVarOccurrence :: AFPInfo -> Term -> Var -> Constraint
accessibleMetaVarOccurrence env term@(Term {nlams = n, hd = h, sp = s, typ = ty}) z
    | h == FV z = SMT.true   -- reached an occurrence of Z itself (whatever its own arguments happen to be)
    | n > 0     = accessibleMetaVarOccurrence env (term { nlams = n - 1, typ = getBodyType ty }) z
    | isFV h || isFun h =
        let hdTyp = getHeadType term
            subs  = accSMT env h hdTyp
            validSubs = [ (s !! (i-1), accCond)
                        | (i, accCond) <- subs
                        , case h of
                            FV v -> v `Set.notMember` freeVars (s !! (i-1))
                            _    -> True ]
            subConstraints = map (\(sub, cond) -> cond SMT.&& accessibleMetaVarOccurrence env sub z) validSubs
        in SMT.or subConstraints
    | otherwise = SMT.false


findSortOrdering :: SMTSolver -> [Sort] -> ES -> IO (Maybe (M.Map Id Integer))
findSortOrdering (Solver _ s _) allSorts rs = do
  (res, msol) <- SMT.solveWith (SMT.solver s) $ do
    sortPrecedence <- smtVarMap @SMT.IntSort allSorts
    let env = AFPInfo { sPrec = sortPrecedence }
    mapM_ (SMT.assert . afpRule env) rs
    return sortPrecedence
  return $ case res of
    SMT.Sat -> msol
    _       -> Nothing

exactlyOne :: [Constraint] -> Constraint
exactlyOne bs =
  SMT.or bs SMT.&&
  SMT.and [ SMT.not (a SMT.&& b)
          | (a, i) <- zip bs [0 :: Int ..]
          , (b, j) <- zip bs [0 ..]
          , i < j ]

type BoolExpr = SMT.Expr SMT.BoolSort

getAllIdsOfTerm :: Term -> [Id]
getAllIdsOfTerm (Term{hd = F i, sp = s}) = i : concatMap getAllIdsOfTerm s
getAllIdsOfTerm (Term{sp = s})           = concatMap getAllIdsOfTerm s

getIDs :: ES -> [Id]
getIDs es = Set.toList . Set.fromList $
  concatMap (\Equation{lhs = l, rhs = r} -> getAllIdsOfTerm l ++ getAllIdsOfTerm r) es

reductionTripleProcessor :: DPProblem -> SMTSolver -> [Sort] -> FunTypMap -> Int -> IO DPProblem
reductionTripleProcessor dpp _ _ _ 0 = return dpp
reductionTripleProcessor dpp@(DPProblem{dprules = dps}) solver@(Solver _ s _) allSorts fTyps k = do
  let fs = getIDs $ rules dpp ++ [ r | SDP{rule = r} <- dps ]
  let fTypsAll = markedTyps (rules dpp) fTyps
  (res, model) <- SMT.solveWith (SMT.solver s) $ do
    sortPrec   <- CPO.Prec  <$> smtVarMap @SMT.IntSort allSorts
    basic      <- CPO.Basic <$> smtVarMap @SMT.BoolSort allSorts
    st         <- CPO.Stat  <$> smtVarMap @SMT.BoolSort fs
    funPrec    <- CPO.Prec  <$> smtVarMap @SMT.IntSort fs
    accessible <- CPO.Acc   <$> smtVarMap @SMT.BoolSort
                    [ (f,i) | f <- fs, i <- [0 .. arity (fTypsAll M.! f) - 1] ]
    let cpoinfo = CPO.CPOInfo { CPO.sorts = allSorts, CPO.sPrec = sortPrec, CPO.stat = st
                          , CPO.fPrec = funPrec, CPO.isBasic = basic, CPO.isAccessible = accessible }
    mapM_ (SMT.assert . SCPOSolver.basicCond cpoinfo fs fTypsAll) allSorts
    mapM_ SMT.assert [ SCPOSolver.accessibleCond cpoinfo f i a b
                     | f <- fs, Typ as b <- [fTypsAll M.! f], (a,i) <- zip as [0..] ]
    forM_ [ r | r@Equation{isRule = True} <- rules dpp ] $ \r ->
      SMT.assert (scpoWeakWrapper cpoinfo (lhs r) (rhs r))
    flags <- forM dps $ \SDP{rule = r} -> do
      b <- SMT.var @SMT.BoolSort
      SMT.assert (scpoWeakWrapper cpoinfo (lhs r) (rhs r))
      SMT.assert (b SMT.==> scpoWrapper cpoinfo (lhs r) (rhs r))
      return b
    SMT.assert (sum [ SMT.ite b (1 :: IntExpr) 0 | b <- flags ] SMT.>=? fromIntegral k)
    return flags
  case (res, model) of
    (SMT.Sat, Just bs) -> return dpp { dprules = [ dp | (dp, False) <- zip dps bs ] }
    _                  -> reductionTripleProcessor dpp solver allSorts fTyps m
 where m = if k == 1 then 0 else 1


markedTyps :: ES -> FunTypMap -> FunTypMap
markedTyps es fTyps = M.union fTyps $ M.fromList
  [ (Id (t <> "#"), ty)
  | F (Id t) <- Set.toList (definedSymbols es)
  , Just ty <- [M.lookup (Id t) fTyps] ]


reductionTripleNCPOProcessor :: DPProblem -> SMTSolver -> [Sort] -> FunTypMap -> Int -> IO DPProblem
reductionTripleNCPOProcessor dpp _ _ _ 0 = return dpp
reductionTripleNCPOProcessor dpp@(DPProblem{dprules = dps}) solver@(Solver _ s _) allSorts fTyps k = do
  let fs = getIDs $ rules dpp ++ [ r | SDP{rule = r} <- dps ]
  let fTypsAll = markedTyps (rules dpp) fTyps
  (res, model) <- SMT.solveWith (SMT.solver s) $ do
    sortPrec   <- NCPOType.Prec  <$> smtVarMap @SMT.IntSort allSorts
    basic      <- NCPOType.Basic <$> smtVarMap @SMT.BoolSort allSorts
    st         <- NCPOType.Stat  <$> smtVarMap @SMT.BoolSort fs
    funPrec    <- NCPOType.Prec  <$> smtVarMap @SMT.IntSort fs
    accessible <- NCPOType.Acc   <$> smtVarMap @SMT.BoolSort
                    [ (f,i) | f <- fs, i <- [0 .. arity (fTypsAll M.! f) - 1] ]
    let cpoinfo = NCPOType.CPOInfo { NCPOType.sorts = allSorts, NCPOType.sPrec = sortPrec, NCPOType.stat = st
                          , NCPOType.fPrec = funPrec, NCPOType.isBasic = basic, NCPOType.isAccessible = accessible }
    mapM_ (SMT.assert . NCPOSolver.basicCond cpoinfo fs fTypsAll) allSorts
    mapM_ SMT.assert [ NCPOSolver.accessibleCond cpoinfo f i a b
                     | f <- fs, Typ as b <- [fTypsAll M.! f], (a,i) <- zip as [0..] ]
    forM_ [ r | r@Equation{isRule = True} <- rules dpp ] $ \r ->
      SMT.assert $ evalState (NCPOOrdering.ncpoWeakWrapper cpoinfo (lhs r) (rhs r)) 0
    flags <- forM dps $ \SDP{rule = r} -> do
      b <- SMT.var @SMT.BoolSort
      let strictC = evalState (NCPOOrdering.ncpoWrapper cpoinfo (lhs r) (rhs r)) 0
      SMT.assert $ (b SMT.==> strictC)
      SMT.assert $ (SMT.not b SMT.==> SMT.bool (lhs r == rhs r))
      return b
    SMT.assert (sum [ SMT.ite b (1 :: IntExpr) 0 | b <- flags ] SMT.>=? fromIntegral k)
    return flags
  case (res, model) of
    (SMT.Sat, Just bs) -> return dpp { dprules = [ dp | (dp, False) <- zip dps bs ] }
    _                  -> reductionTripleNCPOProcessor dpp solver allSorts fTyps m

 where m = if k == 1 then 0 else 1



{-
#################################################################################################################
#################################################################################################################
#################################################################################################################
#################################################################################################################
#################################################################################################################
-}


reductionTripleNCPOProcessorFilter :: DPProblem -> SMTSolver -> [Sort] -> FunTypMap -> Int -> M.Map Id Integer -> IO (DPProblem, Maybe ProcStep)
reductionTripleNCPOProcessorFilter dpp _ _ _ 0 _ = return (dpp, Nothing)
reductionTripleNCPOProcessorFilter dpp@(DPProblem{dprules = dps}) solver@(Solver _ s _) allSorts fTyps k prec = do
  let fs = getIDs $ rules dpp ++ [ r | SDP{rule = r} <- dps ]
  let fTypsAll = markedTyps (rules dpp) fTyps
  (res, model) <- SMT.solveWith (SMT.solver s) $ do
    sortPrec   <- NCPOType.Prec  <$> smtVarMap @SMT.IntSort allSorts
    basic      <- NCPOType.Basic <$> smtVarMap @SMT.BoolSort allSorts
    st         <- NCPOType.Stat  <$> smtVarMap @SMT.BoolSort fs
    funPrec    <- NCPOType.Prec  <$> smtVarMap @SMT.IntSort fs
    accessible <- NCPOType.Acc   <$> smtVarMap @SMT.BoolSort
                    [ (f,i) | f <- fs, i <- [0 .. arity (fTypsAll M.! f)] ]
    fSet <- NCPOType.Basic <$> smtVarMap @SMT.BoolSort fs
    fIn <- NCPOType.Acc <$> smtVarMap @SMT.BoolSort [ (f,i) | f <- fs, i <- [1 .. arity (fTypsAll M.! f)] ]
    let cpoinfo = NCPOType.CPOInfo { NCPOType.sorts = allSorts, NCPOType.sPrec = sortPrec, NCPOType.stat = st
                          , NCPOType.fPrec = funPrec, NCPOType.isBasic = basic, NCPOType.isAccessible = accessible }
    let cpoFilterInfo = NCPOType.CPOInfoFilter { NCPOType.base = cpoinfo, NCPOType.filterSet = fSet, NCPOType.filterIn = fIn}
    forM_ allSorts $ \so ->
      SMT.assert (sortPrec ! so SMT.=== fromInteger (prec M.! so))
    mapM_ (SMT.assert . NCPOSolver.basicCond cpoinfo fs fTypsAll) allSorts
    mapM_ SMT.assert [ NCPOSolver.accessibleCond cpoinfo f i a b
                     | f <- fs, Typ as b <- [fTypsAll M.! f], (a,i) <- zip as [0..] ]
    forM_ fs $ \f -> do
      let isSet = fSet ! f
      let fTyp = fTypsAll M.! f
      let fSort = getSort fTyp
      consIn <- forM [ (f,i) | i <- [1 .. arity (fTypsAll M.! f)] ] $ \(f,i) -> do
        let alphaI = getIthTyp fTyp i
        SMT.assert ((SMT.not isSet SMT.&& fIn ! (f,i)) SMT.==> SMT.bool (isSameAsSort alphaI fSort))
        return (fIn ! (f,i))
      SMT.assert (SMT.not isSet SMT.==> exactlyOne consIn)
    forM_ [ r | r@Equation{isRule = True} <- rules dpp ] $ \r ->
      SMT.assert $ evalState (NCPOOrdering.ncpoWeakWrapperFilter cpoFilterInfo (lhs r) (rhs r)) 0
    flags <- forM dps $ \SDP{rule = r} -> do
      b <- SMT.var @SMT.BoolSort
      let strictC = evalState (NCPOOrdering.ncpoWrapperFilter cpoFilterInfo (lhs r) (rhs r)) 0
      let weakC = evalState (NCPOOrdering.ncpoWeakWrapperFilter cpoFilterInfo (lhs r) (rhs r)) 0
      SMT.assert $ (b SMT.==> strictC)
      SMT.assert $ weakC
      return b
    SMT.assert (sum [ SMT.ite b (1 :: IntExpr) 0 | b <- flags ] SMT.>=? fromIntegral k)
    return (flags, ((sortPrec, st, funPrec, basic, accessible), fSet, fIn))
  case (res, model) of
    (SMT.Sat, Just (bs, sol)) ->
      return (dpp { dprules = [ dp | (dp, False) <- zip dps bs ] }
             , Just (RTStep [ i | SDP{number = i} <- dps ]
                            [ i | (SDP{number = i}, True) <- zip dps bs ]
                            sol))
    _                  -> reductionTripleNCPOProcessorFilter dpp solver allSorts fTyps m prec

 where m = if k == 1 then 0 else (k-1)


getSort :: Typ -> Id
getSort (Typ _ b) = b

getIthTyp :: Typ -> Int -> Typ
getIthTyp (Typ as a) n = as !! (n-1)

isSameAsSort :: Typ -> Id -> Bool
isSameAsSort (Typ [] c) b = c == b
isSameAsSort _ _ = False



-- |Print the result of a solution attempt to a termination check using DP Framework.
resultDoc :: DPRes -> Doc ann
resultDoc DPRes{proof = Nothing} = emptyDoc
resultDoc DPRes{proof = Just DPProof{afpSortPrec = afpSP, allDPs = sdps, allRules = rs, steps = sts}} =
  let
    dpMap = M.fromList [ (number d, d) | d <- sdps ]
    prettyAFPSortPrec prec =
      hsep . punctuate " >" $ [ hsep . punctuate " ~" $ [ pretty idt | idt <- eqs ]
                          | eqs <- SCPOSolver.sPrecToList (CPO.Prec prec) ]
    -- prettyStatus (Stat m) = vsep $ map (\(idt,s) -> pretty idt <> ":" <+> pretty s) (M.assocs m) Needed when i use mul in the Filter version of reduction triple
  in line <> line <>
    "termination proof by dependency pair framework" <> line <> line <>
    "AFP sort precedence:" <> line <> line <> prettyAFPSortPrec afpSP <> line <> line <>
    -- "status:" <> line <> line <>  prettyStatus st <> line <> line <>
    "dependency pairs: " <> line <> line <> vsep (map pretty sdps) <> line <> line <>
    "steps: " <> line <> line <> vsep (map (stepDoc dpMap rs) sts) <> line <> line



stepDoc :: M.Map Int SDP -> ES -> ProcStep -> Doc ann
stepDoc _ _ (DGStep []) = "the dependency graph has no SCCs"
stepDoc _ _ (DGStep sccs) = "dependency graph SCCs:" <+> (hsep $ punctuate "," $ (map (\x -> encloseSep "{" "}" "," (map pretty x)) sccs))
stepDoc mapsdp _ (SubtermStep sccIdx removed proj) =
  let keys = M.keys proj
  in
    "computable subterm criterion:" <> line <> line <>
    "on the following SCC:" <+> (encloseSep "{" "}" "," (map pretty sccIdx)) <> line <> line <>
    "removed DPs:" <+> (encloseSep "{" "}" "," (map pretty removed)) <> line <> line <>
    "used projection:" <+> (hsep $ punctuate "," $ (map (\k -> "π(" <> pretty k <> ") = " <> pretty ((proj M.! k ) + 1)) keys)) <> line <> line <>
    "proof:" <> line <> vsep (map (subtermCriterionDoc mapsdp removed proj) sccIdx) <> line <> line
stepDoc mapsdp rs (RTStep sccIdx removed sol) =
  let ((_sortPrec, _st, NCPOType.Prec funPrec, _basic, _acc), NCPOType.Basic fSetMap, NCPOType.Acc fInMap) = sol
      fSetKeys = M.keys fSetMap
  in
    "reduction triple:" <> line <> line <>
    "on the following SCC:" <+> (encloseSep "{" "}" "," (map pretty sccIdx)) <> line <> line <>
    "removed DPs:" <+> (encloseSep "{" "}" "," (map pretty removed)) <> line <> line <>
    "precedence:" <+> precedenceListDoc (NCPOSolver.sPrecToList (NCPOType.Prec funPrec)) <> line <> line <>
    "filter:" <+> (hsep $ punctuate "," $ (map (filterDoc fSetMap fInMap) fSetKeys)) <> line <> line <>
    "proof:" <> line <> vsep (map (reductionTripleDoc mapsdp removed fSetMap fInMap) sccIdx) <> line <> line <>
    "rules (weakly oriented):" <> line <>
    indent 2 (vsep (map (ruleLine fSetMap fInMap) [ r | r@Equation{isRule = True} <- rs ])) <> line <> line
stepDoc _ _ (LoopStep i) = "Trivial loop:" <+> braces (pretty i)


filterDoc :: M.Map Id Bool -> M.Map (Id, Int) Bool -> Id -> Doc ann
filterDoc fSet fIn f
 | fSet M.! f = "π(" <> pretty f <> ") =" <+> brackets (hcat (punctuate "," (map pretty (positions f fIn))))
 | otherwise = "π(" <> pretty f <> ") = " <> pretty (head $ positions f fIn)

positions :: Id -> M.Map (Id, Int) Bool -> [Int]
positions x fIn = [i | ((g, i), True) <- M.toList fIn, g == x]


precedenceListDoc :: [[Id]] -> Doc ann
precedenceListDoc [] = emptyDoc
precedenceListDoc (xs:[]) = precedenceDoc xs
precedenceListDoc (xs:ys) = precedenceDoc xs <+> ">" <+> precedenceListDoc ys

precedenceDoc :: [Id] -> Doc ann
precedenceDoc [] = emptyDoc
precedenceDoc (z:[]) = pretty z
precedenceDoc (z:zs) = pretty z <+> "~" <+> precedenceDoc zs

subtermCriterionDoc :: M.Map Int SDP -> [Int] -> M.Map Head Int -> Int -> Doc ann
subtermCriterionDoc mapsdp removedIdx proj i = braces (pretty i) <+> pretty projectedLhs <+> sign <+> pretty projectedRhs
 where currentRule = rule $ mapsdp M.! i
       currentLhs = lhs currentRule
       currentRhs = rhs currentRule
       projectedLhs = projectTerm currentLhs proj
       projectedRhs = projectTerm currentRhs proj
       sign = if i `elem` removedIdx then "⊳" else "="


reductionTripleDoc :: M.Map Int SDP -> [Int] -> M.Map Id Bool -> M.Map (Id, Int) Bool -> Int -> Doc ann
reductionTripleDoc mapsdp removedIdx fSet fIn i = braces (pretty i) <+> pretty filteredLhs <+> sign <+> pretty filteredRhs
 where currentRule = rule $ mapsdp M.! i
       currentLhs = lhs currentRule
       currentRhs = rhs currentRule
       filteredLhs = filterTerm fSet fIn currentLhs
       filteredRhs = filterTerm fSet fIn currentRhs
       sign = if i `elem` removedIdx then ">" else ">="


projectTerm :: Term -> M.Map Head Int -> Term
projectTerm (Term{hd = h, sp = s}) proj = s !! (proj M.! h)

filterTerm :: M.Map Id Bool -> M.Map (Id, Int) Bool -> Term -> Term
filterTerm fSet fIn t@(Term { hd = F h, sp = s })
  | M.findWithDefault True h fSet =
      t { sp = [ filterTerm fSet fIn a | (a, i) <- zip s [1 ..], i `elem` positions h fIn ] }
  | otherwise =
      let arg = filterTerm fSet fIn (s !! (head (positions h fIn) - 1))
      in arg { nlams = nlams t + nlams arg }
filterTerm fSet fIn t = t { sp = map (filterTerm fSet fIn) (sp t) }


ruleLine :: M.Map Id Bool -> M.Map (Id, Int) Bool -> Equation -> Doc ann
ruleLine fSet fIn r =
  pretty (filterTerm fSet fIn (lhs r)) <+> "≥" <+> pretty (filterTerm fSet fIn (rhs r))