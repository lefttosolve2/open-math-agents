import OMAStatements.S_mse_2026011
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2026011.main := by
  intro x n hs
  have h : ∀ m : ℕ, 2 ^ m * Real.sin (x / 2 ^ m) * ∏ k ∈ Finset.Icc 1 m, Real.cos (x / 2 ^ k) = Real.sin x := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (by omega)]
      have e : Real.sin (x / 2 ^ k) = 2 * Real.sin (x / 2 ^ (k + 1)) * Real.cos (x / 2 ^ (k + 1)) := by
        rw [← Real.sin_two_mul]
        congr 1
        rw [pow_succ]
        first
        | ring
        | (field_simp; ring)
        | field_simp
      rw [e] at ih
      linear_combination ih
  rw [eq_div_iff (mul_ne_zero (by positivity) hs), ← h n]
  ring
