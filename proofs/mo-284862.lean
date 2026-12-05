import OMAStatements.S_mo_284862
import Mathlib

/-!
Suppose a point `p` is fixed by every automorphism. Since there are at least two points, take a
point `q` different from `p`. By transitivity some `g` in the group sends `p` to `q`, but `g`
fixes `p`, so `q = p`, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_284862.main := by
  intro k _ _ _ X G _ htrans
  refine Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨q, hq⟩ := exists_ne p
  obtain ⟨g, hg⟩ := htrans p q
  exact hq (hg.symm.trans (hp g.val))
