{-# LANGUAGE OverloadedStrings #-}

module DPSpec(dpSpecs) where

import qualified Data.Text.IO as TIO
import Test.Hspec (Spec, describe, it, shouldBe, shouldNotBe, runIO, expectationFailure)
import qualified ARI
import Equation.Type
import Term.Type
import Typ.Type
import Utils.SMT
import Termination.AFP.Solver
import Utils.Parse
import Utils.Type
import Utils.InputProcessing
import Control.Monad (forM_)
import Termination.DPStatic.Solver
import Control.Monad.State (evalState)
import qualified Data.Set as Set
import qualified Data.Map.Strict as M
import Term.Ops (mkTerm)

import qualified Predefined.Fun  as Fun
import qualified Predefined.Var  as Var
import qualified Predefined.DB   as DB
import qualified Predefined.Typ  as Typ
import qualified Predefined.Sort as Sort

example_8_result = [Candidate {term = Term {nlams = 0, hd = F (Id "rec"), sp = [Term {nlams = 0, hd = FV (Named (Id "H")), sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [] (Id "ord")},Term {nlams = 0, hd = FV (Named (Id "K")), sp = [], typ = Typ [] (Id "nat")},Term {nlams = 2, hd = FV (Named (Id "F")), sp = [Term {nlams = 0, hd = DB 1, sp = [], typ = Typ [] (Id "ord")},Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "ord"),Typ [] (Id "nat")] (Id "nat")},Term {nlams = 2, hd = FV (Named (Id "G")), sp = [Term {nlams = 1, hd = DB 2, sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "nat")] (Id "ord")},Term {nlams = 1, hd = DB 1, sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "nat")] (Id "nat")}], typ = Typ [Typ [Typ [] (Id "nat")] (Id "ord"),Typ [Typ [] (Id "nat")] (Id "nat")] (Id "nat")}], typ = Typ [] (Id "nat")}, condition = [(FV (Named (Id "G")),2)]}]

example_26_metafied = Term {nlams = 0, hd = F (Id "rec"), sp = [Term {nlams = 0, hd = FV (Named (Id "H")), sp = [Term {nlams = 0, hd = FV (Fresh 0), sp = [], typ = Typ [] (Id "nat")}], typ = Typ [] (Id "ord")},Term {nlams = 0, hd = FV (Named (Id "K")), sp = [], typ = Typ [] (Id "nat")},Term {nlams = 2, hd = FV (Named (Id "F")), sp = [Term {nlams = 0, hd = DB 1, sp = [], typ = Typ [] (Id "ord")},Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "ord"),Typ [] (Id "nat")] (Id "nat")},Term {nlams = 2, hd = FV (Named (Id "G")), sp = [Term {nlams = 1, hd = DB 2, sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "nat")] (Id "ord")},Term {nlams = 1, hd = DB 1, sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "nat")] (Id "nat")}], typ = Typ [Typ [Typ [] (Id "nat")] (Id "ord"),Typ [Typ [] (Id "nat")] (Id "nat")] (Id "nat")}], typ = Typ [] (Id "nat")}

example_29_sdps = [SDP {number = 1, rule = Equation {lhs = Term {nlams = 0, hd = F (Id "rec#"), sp = [Term {nlams = 0, hd = F (Id "s"), sp = [Term {nlams = 0, hd = FV (Named (Id "X")), sp = [], typ = Typ [] (Id "ord")}], typ = Typ [] (Id "ord")},Term {nlams = 0, hd = FV (Named (Id "K")), sp = [], typ = Typ [] (Id "nat")},Term {nlams = 2, hd = FV (Named (Id "F")), sp = [Term {nlams = 0, hd = DB 1, sp = [], typ = Typ [] (Id "ord")},Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "ord"),Typ [] (Id "nat")] (Id "nat")},Term {nlams = 2, hd = FV (Named (Id "G")), sp = [Term {nlams = 1, hd = DB 2, sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "nat")] (Id "ord")},Term {nlams = 1, hd = DB 1, sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "nat")] (Id "nat")}], typ = Typ [Typ [Typ [] (Id "nat")] (Id "ord"),Typ [Typ [] (Id "nat")] (Id "nat")] (Id "nat")}], typ = Typ [] (Id "nat")}, rhs = Term {nlams = 0, hd = F (Id "rec#"), sp = [Term {nlams = 0, hd = FV (Named (Id "X")), sp = [], typ = Typ [] (Id "ord")},Term {nlams = 0, hd = FV (Named (Id "K")), sp = [], typ = Typ [] (Id "nat")},Term {nlams = 2, hd = FV (Named (Id "F")), sp = [Term {nlams = 0, hd = DB 1, sp = [], typ = Typ [] (Id "ord")},Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "ord"),Typ [] (Id "nat")] (Id "nat")},Term {nlams = 2, hd = FV (Named (Id "G")), sp = [Term {nlams = 1, hd = DB 2, sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "nat")] (Id "ord")},Term {nlams = 1, hd = DB 1, sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "nat")] (Id "nat")}], typ = Typ [Typ [Typ [] (Id "nat")] (Id "ord"),Typ [Typ [] (Id "nat")] (Id "nat")] (Id "nat")}], typ = Typ [] (Id "nat")}, isRule = True}, sdpCondition = [(FV (Named (Id "F")),2)]},SDP {number = 2, rule = Equation {lhs = Term {nlams = 0, hd = F (Id "rec#"), sp = [Term {nlams = 0, hd = F (Id "lim"), sp = [Term {nlams = 1, hd = FV (Named (Id "H")), sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "nat")] (Id "ord")}], typ = Typ [] (Id "ord")},Term {nlams = 0, hd = FV (Named (Id "K")), sp = [], typ = Typ [] (Id "nat")},Term {nlams = 2, hd = FV (Named (Id "F")), sp = [Term {nlams = 0, hd = DB 1, sp = [], typ = Typ [] (Id "ord")},Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "ord"),Typ [] (Id "nat")] (Id "nat")},Term {nlams = 2, hd = FV (Named (Id "G")), sp = [Term {nlams = 1, hd = DB 2, sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "nat")] (Id "ord")},Term {nlams = 1, hd = DB 1, sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "nat")] (Id "nat")}], typ = Typ [Typ [Typ [] (Id "nat")] (Id "ord"),Typ [Typ [] (Id "nat")] (Id "nat")] (Id "nat")}], typ = Typ [] (Id "nat")}, rhs = Term {nlams = 0, hd = F (Id "rec#"), sp = [Term {nlams = 0, hd = FV (Named (Id "H")), sp = [Term {nlams = 0, hd = FV (Fresh 0), sp = [], typ = Typ [] (Id "nat")}], typ = Typ [] (Id "ord")},Term {nlams = 0, hd = FV (Named (Id "K")), sp = [], typ = Typ [] (Id "nat")},Term {nlams = 2, hd = FV (Named (Id "F")), sp = [Term {nlams = 0, hd = DB 1, sp = [], typ = Typ [] (Id "ord")},Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "ord"),Typ [] (Id "nat")] (Id "nat")},Term {nlams = 2, hd = FV (Named (Id "G")), sp = [Term {nlams = 1, hd = DB 2, sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "nat")] (Id "ord")},Term {nlams = 1, hd = DB 1, sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "nat")] (Id "nat")}], typ = Typ [Typ [Typ [] (Id "nat")] (Id "ord"),Typ [Typ [] (Id "nat")] (Id "nat")] (Id "nat")}], typ = Typ [] (Id "nat")}, isRule = True}, sdpCondition = [(FV (Named (Id "G")),2)]}]

example_47_scc = [[SDP {number = 1, rule = Equation {lhs = Term {nlams = 0, hd = F (Id "map#"), sp = [Term {nlams = 1, hd = FV (Named (Id "Z")), sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "nat")] (Id "nat")},Term {nlams = 0, hd = F (Id "cons"), sp = [Term {nlams = 0, hd = FV (Named (Id "H")), sp = [], typ = Typ [] (Id "nat")},Term {nlams = 0, hd = FV (Named (Id "T")), sp = [], typ = Typ [] (Id "list")}], typ = Typ [] (Id "list")}], typ = Typ [] (Id "list")}, rhs = Term {nlams = 0, hd = F (Id "map#"), sp = [Term {nlams = 1, hd = FV (Named (Id "Z")), sp = [Term {nlams = 0, hd = DB 0, sp = [], typ = Typ [] (Id "nat")}], typ = Typ [Typ [] (Id "nat")] (Id "nat")},Term {nlams = 0, hd = FV (Named (Id "T")), sp = [], typ = Typ [] (Id "list")}], typ = Typ [] (Id "list")}, isRule = True}, sdpCondition = []}]]

parseFileForTest :: FilePath -> IO (Int,[Sort],FunTypMap,Bool,Bool,ES,ES)
parseFileForTest path = do
    input <- TIO.readFile path
    
    let result = processInput path input HRS False False False (parseProblem scARI (ARI.parser))
    
    case result of
        Left e  -> fail $ "Failed to parse test file " ++ path ++ ": " ++ show e
        Right r -> return r


spec_Candidate :: Spec
spec_Candidate = describe "Candidate Unit Tests" $ do
    let testCases = 
            [("./examples/afp/example8.ari", example_8_result)]
    
    forM_ testCases $ \(path, expected) -> 
        it ("computes candidates for" ++ path) $ do
            (_, _, _, _, _, hrs, _) <- parseFileForTest path
            let candidateResult = candidates (rhs $ last hrs) [] (buildMinarMap hrs) (definedSymbols hrs)
            candidateResult `shouldBe` expected

spec_SDP :: Spec
spec_SDP = describe "SDP Unit Tests" $ do

  describe "example8.ari" $ do
    sdps <- runIO $ do
        (_, _, _, _, _, hrs, _) <- parseFileForTest "./examples/afp/example8.ari"
        pure (runStaticDependencyPairs hrs)

    it "produces exactly two SDPs" $
        length sdps `shouldBe` 2

    it "produces the correct SDPs" $
        sdps `shouldBe` example_29_sdps


spec_Graph :: Spec
spec_Graph = describe "Dependency Graph Unit Tests" $ do
    describe "example6.ari" $ do
        sdps <- runIO $ do
            (_, _, _, _, _, hrs, _) <- parseFileForTest "./examples/afp/example6_2.ari"
            pure (runStaticDependencyPairs hrs)
        
        let computedSCCs = nonTrivialSCCs sdps
        
        it "produces three SDPs" $
            length sdps `shouldBe` 3
        
        it "has exactly one SCC" $
            length computedSCCs `shouldBe` 1

        it "computes the SCC correctly" $
            computedSCCs `shouldBe` example_47_scc


spec_Example62 :: Spec
spec_Example62 = describe "Example 62 (map, subterm criterion)" $ do
  (hrs, sorts) <- runIO $ do
    (_, sorts, _, _, _, hrs, _) <- parseFileForTest "./examples/afp/example6_2.ari"
    return (hrs, sorts)

  let sdps    = runStaticDependencyPairs hrs
      initial = DPProblem { dprules = sdps, rules = hrs
                          , mflag = Computable hrs, fflag = Formative }

  it "graph processor leaves exactly one problem with one DP" $
    case dependencyGraphProcessor initial of
      Problems [p] -> map (hd . lhs . rule) (dprules p) `shouldBe` [F (Id "map#")]
      _            -> expectationFailure "expected exactly one sub-problem"

  it "subterm criterion removes that DP" $ do
    Just prec <- findSortOrdering z3 sorts hrs
    case dependencyGraphProcessor initial of
        Problems [p] -> do
            (p', step) <- computableSubtermProcessor z3 p sorts prec
            dprules p' `shouldBe` []
            case step of
                Just (SubtermStep _ removed _) -> removed `shouldBe` map number (dprules p)
                _ -> expectationFailure "expected a SubtermStep"
        _ -> expectationFailure "expected exactly one sub-problem"


-- Setup for the new tests


-- Signature:
--   c : a                    (constructor, unused for now)
--   d : a -> a               (constructor)
--   f : a -> a -> a          (defined)
--   g : a -> a               (defined)
--   h : (a -> b) -> a -> b   (defined, higher-order)
--
-- Rules:
--   (1) f(d(x), y)            -> f(x, y)
--   (2) g(d(x))               -> f(g(x), x)
--   (3) h(λw.F(w), d(y))      -> F(g(y))


leaf :: Head -> Typ -> Term
leaf hd' ty = mkTerm hd' ty []

dOf :: Term -> Term
dOf t = mkTerm Fun.d Typ.a [t]

mkRule :: Term -> Term -> Equation
mkRule l r = Equation { lhs = l, rhs = r, isRule = True }

x, y :: Term
x = leaf Var.x Typ.a
y = leaf Var.y Typ.a

-- λw.F(w) with F : a -> b; mkTerm with a function type adds the λ (nlams = 1)
lamF :: Term
lamF = mkTerm Var.z Typ.ab [leaf DB.zero Typ.a]

rule1, rule2, rule3 :: Equation
rule1 = mkRule (mkTerm Fun.f Typ.a [dOf x, y])
               (mkTerm Fun.f Typ.a [x, y])
rule2 = mkRule (mkTerm Fun.g Typ.a [dOf x])
               (mkTerm Fun.f Typ.a [mkTerm Fun.g Typ.a [x], x])
rule3 = mkRule (mkTerm Fun.h Typ.b [lamF, dOf y])
               (mkTerm Var.z Typ.b [mkTerm Fun.g Typ.a [y]])

testES :: ES
testES = [rule1, rule2, rule3]

testSorts :: [Id]
testSorts = [Sort.a, Sort.b]

testFunTyps :: FunTypMap
testFunTyps = M.fromList
  [ (Id "c", Typ.a)
  , (Id "d", Typ.aa)
  , (Id "f", Typ.aaa)
  , (Id "g", Typ.aa)
  , (Id "h", Typ [Typ.ab, Typ.a] Sort.b)
  ]

-- Test defined Symbols

spec_Defined_Symbol :: Spec
spec_Defined_Symbol = describe "Test defined symbols function" $ do
    it "Finds all defined Symbols" $ do
        let setOfSymbols = definedSymbols testES
        setOfSymbols `shouldBe` (Set.fromList [Fun.f, Fun.g, Fun.h])

-- Test Candidates

spec_Candidate_2 :: Spec
spec_Candidate_2 = describe "Test computation of candidates" $ do
    let setOfSymbols = definedSymbols testES
    let minarMap = buildMinarMap testES
    it "Find candidates of rule 1" $ do
        let rhs1 = (mkTerm Fun.f Typ.a [x, y])
        let candidatesOfRhs1 = [Candidate rhs1 []]
        (candidates rhs1 [] minarMap setOfSymbols) `shouldBe` candidatesOfRhs1

    it "Find candidates of rule 2" $ do
        let rhs2 = (mkTerm Fun.f Typ.a [mkTerm Fun.g Typ.a [x], x])
        let candidatesOfRhs2 = [Candidate rhs2 [], Candidate (mkTerm Fun.g Typ.a [x]) []]
        (candidates rhs2 [] minarMap setOfSymbols) `shouldBe` candidatesOfRhs2

    it "Find candidates of rule 3" $ do
        let rhs3 = (mkTerm Var.z Typ.b [mkTerm Fun.g Typ.a [y]])
        let candidatesOfRhs3 = [Candidate (mkTerm Fun.g Typ.a [y]) [(Var.z,1)]]
        (candidates rhs3 [] minarMap setOfSymbols) `shouldBe` candidatesOfRhs3
    
    it "Candidate under a lambda" $ do
        let t = mkTerm Fun.g Typ.aa [leaf DB.zero Typ.a]     -- λw.g(w)
        candidates t [] minarMap setOfSymbols `shouldBe` [Candidate (mkTerm Fun.g Typ.a [leaf DB.zero Typ.a]) []]

    it "Candidate in nested Free variables" $ do
        let t = mkTerm Var.z Typ.a [mkTerm Var.zp Typ.a [mkTerm Fun.g Typ.a [y]]]
        candidates t [] minarMap setOfSymbols `shouldBe` [Candidate (mkTerm Fun.g Typ.a [y]) [(Var.zp, 1), (Var.z, 1)]]

-- Test metafy

spec_Metafy :: Spec
spec_Metafy = describe "Test the metafy function" $ do
    it "Correctly metafys loose index" $ do
        let t = mkTerm Fun.g Typ.a [leaf DB.zero Typ.a]
        evalState (metafy t) 0 `shouldBe` mkTerm Fun.g Typ.a [leaf Var.fresh0 Typ.a]
    -- TODO: Add more tests

dpSpecs :: Spec
dpSpecs = describe "DP" $ do
  spec_Candidate
  spec_SDP
  spec_Graph
  spec_Example62
  spec_Defined_Symbol
  spec_Candidate_2
  spec_Metafy