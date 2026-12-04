import OMAStatements.S_mse_823503
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_823503.main := by
  have key : ∀ n, 4 ≤ n → (∑ k ∈ Finset.Icc 1 n, (Nat.factorial k) ^ 2) % 5 = 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.add_mod, ih]
      have h5 : 5 ∣ Nat.factorial (m + 1) := Nat.dvd_factorial (by norm_num) (by omega)
      have h25 : 5 ∣ (Nat.factorial (m + 1)) ^ 2 := dvd_pow h5 two_ne_zero
      omega
  intro n hn ⟨m, hm⟩
  rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | h4
  · have hs : (∑ k ∈ Finset.Icc 1 2, (Nat.factorial k) ^ 2) = 5 := by decide
    rw [hs] at hm
    have : m ≤ 3 := by nlinarith
    interval_cases m <;> omega
  · have hs : (∑ k ∈ Finset.Icc 1 3, (Nat.factorial k) ^ 2) = 41 := by decide
    rw [hs] at hm
    have : m ≤ 7 := by nlinarith
    interval_cases m <;> omega
  · have h := key n h4
    rw [hm, Nat.mul_mod] at h
    have h5 : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases hr : m % 5 <;> omega
