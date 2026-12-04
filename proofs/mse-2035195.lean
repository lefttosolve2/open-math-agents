import OMAStatements.S_mse_2035195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2035195.main := by
  intro k hk
  have geo : ∀ n : ℕ, 99 * (∑ i ∈ Finset.range n, (100 : ℕ) ^ i) + 1 = 100 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [ih]
  have hlow : 100 ^ (k - 1) ≤ ∑ i ∈ Finset.range k, (100 : ℕ) ^ i :=
    Finset.single_le_sum (f := fun i => (100 : ℕ) ^ i) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have g := geo k
  generalize ∑ i ∈ Finset.range k, (100 : ℕ) ^ i = S at hlow g ⊢
  have e1 : 100 ^ (k - 1) = 10 ^ k * 10 ^ (k - 2) := by
    rw [← pow_add, show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_mul]
    congr 1
    omega
  have e2 : 10 ≤ 10 ^ (k - 2) := by
    calc (10 : ℕ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hT : 1000 ≤ 10 ^ k := by
    calc (1000 : ℕ) = 10 ^ 3 := by norm_num
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hk2 : (100 : ℕ) ^ k = 10 ^ k * 10 ^ k := by
    rw [show (100 : ℕ) = 10 * 10 by norm_num, mul_pow]
  obtain ⟨t, ht⟩ : ∃ t, 10 ^ k = t + 1 := ⟨10 ^ k - 1, by omega⟩
  rw [ht] at e1 hk2 hT
  rw [hk2] at g
  have hS : 10 * (t + 1) ≤ S := by nlinarith [Nat.mul_le_mul_left (t + 1) e2]
  refine ⟨by omega, fun hp => ?_⟩
  have hfac : 99 * S = t * (t + 2) := by nlinarith [g]
  have hd : S ∣ t * (t + 2) := ⟨99, by rw [← hfac]; ring⟩
  rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h1
  · have := Nat.le_of_dvd (by omega) h1
    omega
  · have := Nat.le_of_dvd (by omega) h1
    omega
