import OMAStatements.S_mse_528168
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_528168.main := by
  intro n A hn h
  obtain ⟨k, rfl⟩ := hn
  have h1 : A.det ^ 2 = 2 ^ (2 * k + 1) := by
    rw [← Matrix.det_pow, h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have h2 : (A.det / 2 ^ k) ^ 2 = 2 := by
    rw [div_pow, h1, div_eq_iff (by positivity)]
    ring
  have h4 : ((A.det / 2 ^ k : ℚ) : ℝ) ^ 2 = 2 := by exact_mod_cast h2
  have h3 : ((|A.det / 2 ^ k| : ℚ) : ℝ) = Real.sqrt 2 := by
    rw [← h4, Real.sqrt_sq_eq_abs, Rat.cast_abs]
  exact irrational_sqrt_two ⟨_, h3⟩
