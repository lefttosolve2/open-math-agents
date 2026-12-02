import OMAStatements.S_mo_107726
import Mathlib

/-!
Proof of mo-107726. All families live in the eight subsets of `Fin 3`, so every claim is a
finite check, done by `decide`: `S` contains `∅` and is union-closed, the join-irreducibles of
`L` are the three singletons, and those of `S` are `{1}`, `{2}`, `{0,1}` and `{0,2}`.
-/

open OMA.S_mo_107726

theorem OMA.solution : type_of% @OMA.S_mo_107726.main := by
  unfold J S L
  decide
