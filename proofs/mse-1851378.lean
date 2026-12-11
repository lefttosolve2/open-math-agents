import OMAStatements.S_mse_1851378
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1851378.main := by
  intro x y hx hy
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ x = a ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, (Real.sq_sqrt hx.le).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 < b ∧ y = b ^ 2 :=
    ⟨Real.sqrt y, Real.sqrt_pos.mpr hy, (Real.sq_sqrt hy.le).symm⟩
  rw [Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (mul_pos hb ha)]
  nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b))]
