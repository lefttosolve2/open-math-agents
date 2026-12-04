import OMAStatements.S_mo_109471
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb
  have hb2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have h1 : inner ℝ b ((c / ‖b‖ ^ 2) • b) = c := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  show inner ℝ b ((c / ‖b‖ ^ 2) • b) = c ∧
    (inner ℝ b x = c → ‖x‖ ^ 2 = ‖(c / ‖b‖ ^ 2) • b‖ ^ 2 + ‖x - (c / ‖b‖ ^ 2) • b‖ ^ 2)
  refine ⟨h1, fun hx => ?_⟩
  have h2 : inner ℝ ((c / ‖b‖ ^ 2) • b) (x - (c / ‖b‖ ^ 2) • b) = 0 := by
    rw [real_inner_smul_left, inner_sub_right, hx, h1]
    simp
  have h3 : (c / ‖b‖ ^ 2) • b + (x - (c / ‖b‖ ^ 2) • b) = x := by abel
  have h4 := norm_add_sq_real ((c / ‖b‖ ^ 2) • b) (x - (c / ‖b‖ ^ 2) • b)
  rw [h3, h2] at h4
  linarith
