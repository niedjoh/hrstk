{-# LANGUAGE OverloadedStrings #-}

module WellBehavedSpec (wbSpecs) where

import Data.Text (Text)
import Test.Hspec (Spec, describe, it, shouldBe)

import Utils.Type (Id(..),Var(..))
import Typ.Type (Typ(..))
import Term.Type (Term(..),Head(..))
import Term.Ops (mkTerm)
import WellBehaved (isEtaReducible,etaReduceNonFVAnchorsAtRoot)

import qualified Predefined.Typ as Typ 
import qualified Predefined.DB as DB
import qualified Predefined.Var as Var
import qualified Predefined.Fun as Fun

dummyTyp :: Typ
dummyTyp = Typ [] (Id "N")

-- Creates a De Bruijn index variable: DB n
db :: Int -> Term
db n = Term { nlams = 0, hd = DB n, sp = [], typ = dummyTyp }

-- Creates a Free Variable: FV "name"
fv :: Text -> Term
fv name = Term { nlams = 0, hd = FV (Named (Id name)), sp = [], typ = dummyTyp }

-- Creates a standard Function Symbol: F "name"
func :: Text -> Term
func name = Term { nlams = 0, hd = F (Id name), sp = [], typ = dummyTyp }

-- Applies a list of argument terms to a head term (builds the spine)
app :: Term -> [Term] -> Term
app t args = t { sp = args }

-- Wraps a term in 'n' lambdas
lam :: Int -> Term -> Term
lam n t = t { nlams = n }

spec_isEtaReducible :: Spec
spec_isEtaReducible = do
  let t = lam 2 (app (db 2) [ lam 1 (app (db 2) [db 0]), db 0 ])
  describe "isEtaReducible" $ do
    it "can handle multiple lambdas" $ do
      isEtaReducible t `shouldBe` True
  

spec_etaReduceNonFVAnchorsAtRoot :: Spec
spec_etaReduceNonFVAnchorsAtRoot = do
  let t1 = mkTerm Fun.f Typ.a [ mkTerm Var.x Typ.aa [ mkTerm Fun.g Typ.aa []
                                                    , mkTerm DB.zero Typ.a []
                                                    ]
                              , mkTerm Var.y Typ.a []
                              ]
      t2 = mkTerm Fun.f Typ.a [ mkTerm Var.x Typ.aa [ mkTerm Fun.f Typ.aa [ mkTerm DB.zero Typ.aa []
                                                                          , mkTerm Fun.g Typ.a [ mkTerm DB.zero Typ.a [] ]
                                                                          ]
                                                    , mkTerm DB.zero Typ.a []
                                                    ]
                              , mkTerm Var.y Typ.a []
                              ]
           
      t3 = mkTerm Fun.f Typ.a [ mkTerm Var.x Typ.aa [ mkTerm Var.z Typ.aa [ mkTerm DB.zero Typ.a [] ]
                                                    , mkTerm DB.zero Typ.a []
                                                    ]
                              , mkTerm Var.y Typ.a []
                              ]
      t4 = app (func "f") [app (fv "F") [lam 1 (app (func "g") [lam 1 (app (db 1) [db 0])])]]
      t4' = app (func "f") [app (fv "F") [func "g"]]
      t5 = app (func "f") [app (fv "F") [ lam 1 (app (func "g") [db 0])
                                        , lam 1 (app (func "g") [db 0])
                                        , app (func "g") [app (func "g") []]] ]
      t5' = app (func "f") [app (fv "F") [ func "g", func "g", app (func "g") [app (func "g") []]] ]
      t6 = app (func "f") [app (fv "F") [app (func "g") [lam 1 (app (func "g") [db 0])]]]
      t7 = app (func "f") [app (fv "F") [lam 1 (app (func "g") [app (db 0) [func "a"]])]]
      t8 = app (func "f") [app (fv "F") [lam 1 (app (func "g") [lam 1 (db 0)])]]
      t9 = app (func "f") [app (fv "F") [lam 1 (app (func "h") [lam 1 (app (func "k") [db 0]), db 0])]]
      t9' = app (func "f") [app (fv "F") [app (func "h") [lam 1 (app (func "k") [db 0])]]]
      t10 = lam 1  $ app (fv "F") [ lam 2 (app (db 2) [ lam 1 (app (db 2) [db 0]), db 0 ]) ]
      t10' = lam 1 $ app (fv "F") [db 0]
  describe "etaReduceAnchorsAtRoot " $ do
    it "well-behaved term #1 stays the same" $ do
      etaReduceNonFVAnchorsAtRoot t1 `shouldBe` t1
    it "well-behaved term #2 stays the same" $ do
      etaReduceNonFVAnchorsAtRoot t2 `shouldBe` t2
    it "well-behaved term #3 stays the same" $ do
      etaReduceNonFVAnchorsAtRoot t3 `shouldBe` t3
    it "nested lambda gets transformed" $ do
      (etaReduceNonFVAnchorsAtRoot t4) `shouldBe` t4'
    it "lambdas get reduced at multiple argument positions" $ do
      (etaReduceNonFVAnchorsAtRoot  t5) `shouldBe` t5'
    it "lambdas at non-FV argument position do not get reduced" $ do
      (etaReduceNonFVAnchorsAtRoot  t6) `shouldBe` t6
    it "does not reduce when the bound variable is applied" $ do
      etaReduceNonFVAnchorsAtRoot  t7 `shouldBe` t7
    it "does not reduce when the last argument has its own binder" $ do
      etaReduceNonFVAnchorsAtRoot  t8 `shouldBe` t8
    it "keeps lambdas under function symbols" $ do
      etaReduceNonFVAnchorsAtRoot  t9 `shouldBe` t9'
    it "can handle multiple lambdas" $ do
      etaReduceNonFVAnchorsAtRoot t10 `shouldBe` t10'

wbSpecs :: Spec
wbSpecs = describe "WellBehaved" $ do
    spec_isEtaReducible
    spec_etaReduceNonFVAnchorsAtRoot

