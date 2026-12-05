import OMAStatements.S_mo_392844
import Mathlib

/-!
For the first part, choose `x` with `q x = f 1` and let `g r = r • x`. Then
`q (g r) = r • f 1 = f r`. For the second part, the group `H d` is isomorphic to the `p`-adic
integers, where `0 ≠ 1`, so it is not a subsingleton, although `d ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392844.main := by
  intro R _ _ _ _ _ _ p _ d hd H _ e
  refine ⟨?_, ?_⟩
  · intro X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hq f
    obtain ⟨x, hx⟩ := hq (f 1)
    refine ⟨(ContinuousLinearMap.id R R).smulRight x, fun m => ?_⟩
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, map_smul, hx,
      ← map_smul f, smul_eq_mul, mul_one]
  · intro h
    have hs := h d hd.ne'
    exact zero_ne_one (e.symm.injective (hs.elim (e.symm 0) (e.symm 1)))
