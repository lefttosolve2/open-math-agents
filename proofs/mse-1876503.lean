import OMAStatements.S_mse_1876503
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1876503.main := by
  have key : ∀ n : ℕ, 1 ≤ n → 2 * (n : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ n := by
    intro n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (n : ℝ) by
      have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      linarith) n
    rw [mul_one_div_cancel hpos.ne'] at h
    have e2 : ((n : ℝ) + 1) ^ n = (n : ℝ) ^ n * (1 + 1 / (n : ℝ)) ^ n := by
      rw [← mul_pow, mul_add, mul_one, mul_one_div_cancel hpos.ne']
    rw [e2]
    have hp : (0 : ℝ) < (n : ℝ) ^ n := by positivity
    nlinarith
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.prod_range_succ]
  | succ n hn ih =>
    rw [Finset.prod_range_succ]
    have kN : 2 * n ^ n ≤ (n + 1) ^ n := by exact_mod_cast key n (by omega)
    have a1 : (∏ i ∈ Finset.range n, (2 * i + 1)) * (2 * n + 1) < n ^ n * (2 * n + 1) :=
      Nat.mul_lt_mul_of_lt_of_le ih le_rfl (by omega)
    have hp : 0 < n ^ n := by positivity
    calc (∏ i ∈ Finset.range n, (2 * i + 1)) * (2 * n + 1) < n ^ n * (2 * n + 1) := a1
      _ ≤ (n + 1) ^ (n + 1) := by rw [pow_succ]; nlinarith
