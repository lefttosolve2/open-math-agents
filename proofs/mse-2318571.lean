import OMAStatements.S_mse_2318571
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2318571.main := by
  intro n hn
  have h2n : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      omega
  have hc : (2 : ℝ) * n ≤ 2 ^ n := by exact_mod_cast h2n n hn
  have h1n : (1 : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.one_le_two_pow
  have hx : 1 / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact h1n
  have hb : 1 + (n : ℝ) * (-(1 / (2 : ℝ) ^ n)) ≤ (1 + -(1 / (2 : ℝ) ^ n)) ^ n :=
    one_add_mul_le_pow (by linarith) n
  have hnn : (n : ℝ) * (1 / (2 : ℝ) ^ n) ≤ 1 / 2 := by
    rw [mul_one_div]
    first
      | (rw [div_le_iff₀ (by positivity)]; linarith)
      | (rw [div_le_iff (by positivity)]; linarith)
  calc (1 : ℝ) / 2 ≤ 1 + (n : ℝ) * (-(1 / (2 : ℝ) ^ n)) := by linarith
    _ ≤ (1 + -(1 / (2 : ℝ) ^ n)) ^ n := hb
    _ = (1 - 1 / (2 : ℝ) ^ n) ^ n := by rw [← sub_eq_add_neg]
