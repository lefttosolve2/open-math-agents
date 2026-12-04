import OMAStatements.S_mo_413968
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_413968.main := by
  intro c φ hφ
  refine ⟨(differentiable_const _).mul hφ, fun z => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  have h : c + (2 : ℕ) * (-c / 2) = 0 := by push_cast; ring
  rw [h, Real.exp_zero, one_mul]
