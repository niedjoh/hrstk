module WellBehaved (etaReduceNonFVAnchorsAtRoot) where

import Term.Type (Term(..),Head(..))
import Term.Ops (shiftDB, containsDBrel)

-- | Eta-reduces, at the root, every anchor that is an abstraction and not headed by a var
-- All other subterms are only traversed, not changed, so they stay eta-long.
etaReduceNonFVAnchorsAtRoot :: Term -> Term
etaReduceNonFVAnchorsAtRoot s@(Term {hd = FV _}) = s{sp = map doAnchor (sp s)} where
  doAnchor u@(Term {nlams = n})
    | n > 0     = f (etaReduceNonFVAnchorsAtRoot u)
    | otherwise = etaReduceNonFVAnchorsAtRoot u
    where
      f = case hd u of
        FV _ -> id
        _ -> etaReduceRoot
etaReduceNonFVAnchorsAtRoot s = s{sp = map etaReduceNonFVAnchorsAtRoot (sp s)}

etaReduceRoot :: Term -> Term
etaReduceRoot s@(Term {nlams = n})
  | n == 0 || null (sp s) = s
  | otherwise = let s' = s{sp = init (sp s) ++ [etaReduceRoot (last . sp $ s)]} in
      if isEtaReducible s'
        then etaReduceRoot (dropInnermostLambda s)
        else s

-- | Checks if a term is eta-reducible
isEtaReducible :: Term -> Bool
isEtaReducible Term{nlams = 0} = False
isEtaReducible Term{hd = DB 0} = False
isEtaReducible (Term {sp = []}) = False
isEtaReducible s@(Term{nlams = n})
 | not (isBareDB0 (last . sp $ s)) = False
 | otherwise = not $ containsDBrel (==) (n-1) s{nlams = 0, sp = init (sp s)}

isBareDB0 :: Term -> Bool
isBareDB0 Term{nlams = 0, hd = DB 0, sp = []} = True
isBareDB0 _ = False

-- | Removes the innermost lambda and the last argument:
--   Precondition: xn occurs nowhere else (checked by isEtaReducible).
dropInnermostLambda :: Term -> Term
dropInnermostLambda t = (shiftDB (-1) t {nlams = 0, sp = init (sp t)}){nlams = nlams t - 1}
