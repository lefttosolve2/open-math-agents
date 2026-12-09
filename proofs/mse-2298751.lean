import OMAStatements.S_mse_2298751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2298751.main := by
  intro x hx n _
  have key : ∀ m : ℕ, 2 * Real.sin x * ∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℝ) + 1) * x) = 1 - Real.cos (2 * (m : ℝ) * x) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      have e1 : 2 * ((m : ℝ) + 1) * x = (2 * (m : ℝ) + 1) * x + x := by ring
      have e2 : 2 * (m : ℝ) * x = (2 * (m : ℝ) + 1) * x - x := by ring
      rw [e1, e2, Real.cos_add, Real.cos_sub]
      ring
  rw [eq_div_iff (mul_ne_zero two_ne_zero hx), ← key n]
  ring
