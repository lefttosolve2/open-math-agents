import OMAStatements.S_mo_450065
import Mathlib

/-!
X is affine with slope -9/4. On [0,1] the delayed argument max (t-1) 0 is 0, so the delayed value is 1/2,
and 1/2 * (1 - 1/2) * (-9) = -9/4 is the derivative of X.
-/

theorem OMA.solution : type_of% @OMA.S_mo_450065.main := by
  intro X
  have hX : ∀ t, X t = 1/2 - 9/4 * t := fun t => rfl
  have hm : ∀ t ∈ Set.Icc (0:ℝ) 1, X (max (t-1) 0) = 1/2 := by
    intro t ht
    rw [max_eq_right (by linarith [ht.2]), hX]
    norm_num
  refine ⟨by rw [hX]; norm_num, by rw [hX]; norm_num, fun t ht => ⟨hm t ht, ?_⟩⟩
  rw [hm t ht]
  have h : HasDerivAt X (-(9/4*1)) t := ((hasDerivAt_id t).const_mul (9/4:ℝ)).const_sub (1/2:ℝ)
  convert h using 1
  norm_num
