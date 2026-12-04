import OMAStatements.S_oeis_a397307
import Mathlib

open OMA.S_oeis_a397307 in
theorem OMA.solution : type_of% @OMA.S_oeis_a397307.main := by
  intro n hn
  classical
  unfold a
  apply Finset.card_bij (fun k _ => n - 2 ^ k)
  · intro k hk
    simp only [exponents, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkn, hk1, hp⟩ := hk
    have hle : 2 ^ k ≤ n := by
      by_contra h
      rw [Nat.sub_eq_zero_of_le (by omega)] at hp
      exact Nat.not_prime_zero hp
    simp only [primeRepresentations, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.sub_le _ _), hp, k, by omega, hk1, Nat.sub_add_cancel hle⟩
  · intro k1 hk1 k2 hk2 h
    simp only [exponents, Finset.mem_filter, Finset.mem_range] at hk1 hk2
    have le1 : 2 ^ k1 ≤ n := by
      by_contra h'
      have := hk1.2.2; rw [Nat.sub_eq_zero_of_le (by omega)] at this
      exact Nat.not_prime_zero this
    have le2 : 2 ^ k2 ≤ n := by
      by_contra h'
      have := hk2.2.2; rw [Nat.sub_eq_zero_of_le (by omega)] at this
      exact Nat.not_prime_zero this
    have : 2 ^ k1 = 2 ^ k2 := by omega
    exact Nat.pow_right_injective le_rfl this
  · intro p hp
    simp only [primeRepresentations, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hpn, hpp, k, hk, hk1, hsum⟩ := hp
    refine ⟨k, ?_, by omega⟩
    simp only [exponents, Finset.mem_filter, Finset.mem_range]
    refine ⟨hk, hk1, ?_⟩
    have : n - 2 ^ k = p := by omega
    rw [this]; exact hpp
