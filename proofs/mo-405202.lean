import OMAStatements.S_mo_405202
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405202.main := by
  intro F G hF hG x hx
  obtain ⟨hF1, hF0⟩ := hF x hx
  obtain ⟨hG1, hG0⟩ := hG x hx
  rw [hx]
  simp only [one_pow, neg_smul, one_smul]
  constructor
  · have h2 : ‖-F x + (2 * inner ℝ (F x) (G x)) • G x‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_neg, norm_smul, inner_neg_left, real_inner_smul_right, hF1,
        hG1, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    nlinarith [norm_nonneg (-F x + (2 * inner ℝ (F x) (G x)) • G x)]
  · rw [inner_add_left, inner_neg_left, real_inner_smul_left, hF0, hG0]
    ring
