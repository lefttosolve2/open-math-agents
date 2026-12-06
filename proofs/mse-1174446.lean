import OMAStatements.S_mse_1174446
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1174446.main := by
  have hC : ∀ n : ℕ, 2 ^ n ≤ Nat.centralBinom n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h := Nat.succ_mul_centralBinom_succ k
      have h2 : 2 * (2 * k + 1) * 2 ^ k ≤ (k + 1) * Nat.centralBinom (k + 1) := by
        rw [h]
        exact Nat.mul_le_mul_left _ ih
      have h3 : (k + 1) * (2 ^ k * 2) ≤ (k + 1) * Nat.centralBinom (k + 1) := by
        nlinarith [Nat.zero_le (2 ^ k), Nat.zero_le k, Nat.zero_le (k * 2 ^ k)]
      rw [pow_succ]
      exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos k)
  have heq : ∀ n : ℕ, (Nat.factorial n : ℝ) ^ 2 / (Nat.factorial (2 * n) : ℝ) = 1 / (Nat.centralBinom n : ℝ) := by
    intro n
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
    rw [← h]
    push_cast
    have hf : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
    have hc : (0 : ℝ) < (Nat.centralBinom n : ℝ) := by exact_mod_cast Nat.centralBinom_pos n
    rw [div_eq_div_iff (mul_pos (mul_pos hc hf) hf).ne' hc.ne']
    ring
  have hs : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  show (Nat.factorial n : ℝ) ^ 2 / (Nat.factorial (2 * n) : ℝ) ≤ (1 / 2 : ℝ) ^ n
  rw [heq n, one_div_pow]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hC n
