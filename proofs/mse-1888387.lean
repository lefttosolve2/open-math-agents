import OMAStatements.S_mse_1888387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1888387.main := by
  have aux : ∀ m k : ℕ, m.factorial * m ^ k ≤ (m + k).factorial := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Nat.factorial_succ, pow_succ]
      have hmk : m ≤ m + k + 1 := by omega
      calc m.factorial * (m ^ k * m) = (m.factorial * m ^ k) * m := by ring
        _ ≤ (m + k).factorial * (m + k + 1) := Nat.mul_le_mul ih hmk
        _ = (m + k + 1) * (m + k).factorial := by ring
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => first | decide | simp [Finset.prod_Icc_succ_top, Nat.factorial]
  | succ n hn ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    have h1 := aux (n + 2) n
    have e : n + 2 + n = 2 * (n + 1) := by omega
    rw [e] at h1
    have e2 : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
    rw [e2] at h1
    rw [show n + 1 + 1 = n + 2 from rfl, e2]
    have eL : ((n + 2) * (n + 1).factorial) ^ (n + 1) = ((n + 1).factorial) ^ n * ((n + 2) * (n + 1).factorial * (n + 2) ^ n) := by rw [mul_pow, pow_succ, pow_succ]; ring
    rw [eL]
    have hX : 0 < (n + 2) * (n + 1).factorial * (n + 2) ^ n := by positivity
    calc ((n + 1).factorial) ^ n * ((n + 2) * (n + 1).factorial * (n + 2) ^ n) < (∏ i ∈ Finset.Icc 1 n, (2 * i).factorial) * ((n + 2) * (n + 1).factorial * (n + 2) ^ n) := mul_lt_mul_of_pos_right ih hX
      _ ≤ (∏ i ∈ Finset.Icc 1 n, (2 * i).factorial) * (2 * (n + 1)).factorial := Nat.mul_le_mul_left _ h1
