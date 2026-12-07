import OMAStatements.S_mse_7778
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_7778.main := by
  have key : ∀ n : ℕ, Nat.centralBinom n * Nat.factorial n = 2 ^ n * ∏ i ∈ Finset.range n, (2 * i + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Finset.prod_range_succ, pow_succ]
      have h := Nat.succ_mul_centralBinom_succ k
      calc Nat.centralBinom (k + 1) * ((k + 1) * Nat.factorial k)
          = ((k + 1) * Nat.centralBinom (k + 1)) * Nat.factorial k := by ring
        _ = 2 * (2 * k + 1) * Nat.centralBinom k * Nat.factorial k := by rw [h]
        _ = 2 * (2 * k + 1) * (Nat.centralBinom k * Nat.factorial k) := by ring
        _ = 2 ^ k * 2 * ((∏ i ∈ Finset.range k, (2 * i + 1)) * (2 * k + 1)) := by rw [ih]; ring
  intro n
  have h := key n
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have hf : (Nat.factorial n : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hf]
  exact_mod_cast h
