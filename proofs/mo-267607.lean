import OMAStatements.S_mo_267607
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267607.main := by
  intro lam
  refine ⟨⟨fun h => ?_, fun h x y => ?_⟩, fun h M => ?_⟩
  · have h1 := h 1 1
    unfold OMA.S_mo_267607.V at h1
    norm_num at h1
    linarith
  · unfold OMA.S_mo_267607.V
    nlinarith [sq_nonneg (x^2 - y^2), mul_nonneg (sub_nonneg.2 h) (sq_nonneg (x*y))]
  · have hd : 0 < lam - 2 := by linarith
    obtain ⟨t, h1, h2⟩ : ∃ t : ℝ, 1 ≤ t ∧ |M| + 1 ≤ t * (lam - 2) :=
      ⟨max 1 ((|M| + 1) / (lam - 2)), le_max_left _ _,
        (div_le_iff₀ hd).1 (le_max_right _ _)⟩
    have h3 : t ≤ t^4 := le_self_pow₀ h1 (by norm_num)
    refine ⟨t, t, ?_⟩
    unfold OMA.S_mo_267607.V
    nlinarith [mul_le_mul_of_nonneg_left h3 hd.le, neg_abs_le M]
