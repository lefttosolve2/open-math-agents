import OMAStatements.S_mse_8439
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_8439.main := by
  intro A n hA
  have key : ∀ m : ℕ, 2 ^ m * Real.sin A * ∏ k ∈ Finset.range m, Real.cos (2 ^ k * A) = Real.sin (2 ^ m * A) := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, pow_succ, show (2 : ℝ) ^ j * 2 * A = 2 * (2 ^ j * A) by ring,
        Real.sin_two_mul, ← ih]
      ring
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ two_ne_zero) hA), ← key n]
  ring
