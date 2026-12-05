import OMAStatements.S_mo_212623
import Mathlib

/-!
Every conjunct is a finite computation on explicit lists of natural numbers; the multiset equality is
a permutation of two explicit lists.
-/

theorem OMA.solution : type_of% @OMA.S_mo_212623.main := by
  refine ⟨by decide, by decide, Multiset.coe_eq_coe.mpr (by decide), by decide, by decide,
    by decide, by decide, by decide⟩
