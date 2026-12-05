import OMAStatements.S_mo_262264
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262264.main := by
  intro q φ
  refine le_trans (norm_sum_le _ _) ?_
  have h : ∀ x : ℕ, ‖Complex.exp ((φ x : ℂ) * Complex.I)‖ = 1 := fun x =>
    Complex.norm_exp_ofReal_mul_I (φ x)
  simp only [h, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl
