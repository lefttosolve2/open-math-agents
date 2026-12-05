import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H1_R3
import Mathlib

/-!
# Unitary perfect numbers have at least two prime factors and are composite

A unitary perfect number is positive and not `1`. Its proper unitary divisors must be `1` when it
is a prime power, so no unitary perfect number is a prime power; in particular it is not prime, and
the prime factors cannot number fewer than two.
-/

private theorem ne_prime_pow {n p k : ℕ} (hp : p.Prime)
    (hn : Erdos1052.IsUnitaryPerfect n) : n ≠ p ^ k := by
  rintro rfl
  have hne1 : p ^ k ≠ 1 := by
    intro h1
    rw [h1] at hn
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne1 (pow_zero p)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hsum : ∑ i ∈ Erdos1052.properUnitaryDivisors (p ^ (j + 1)), i = p ^ (j + 1) := hn.1
  have hsub : Erdos1052.properUnitaryDivisors (p ^ (j + 1)) ⊆ {1} := by
    intro d hd
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_singleton] at hd ⊢
    obtain ⟨⟨hd1, hdlt⟩, hdvd, hcop⟩ := hd
    obtain ⟨i, hik, hi⟩ := (Nat.dvd_prime_pow hp).1 hdvd
    subst hi
    cases i with
    | zero => rfl
    | succ m =>
      exfalso
      have hlt : m + 1 < j + 1 := (Nat.pow_lt_pow_iff_right hp.one_lt).1 hdlt
      have hsplit : p ^ (j + 1) / p ^ (m + 1) = p ^ (j + 1 - (m + 1)) :=
        Nat.pow_div (by omega) hp.pos
      rw [hsplit] at hcop
      have hpd : p ∣ p ^ (m + 1) := dvd_pow_self p (Nat.succ_ne_zero m)
      have hpm : p ∣ p ^ (j + 1 - (m + 1)) := dvd_pow_self p (by omega)
      have hpeq : p = 1 := Nat.eq_one_of_dvd_coprimes hcop hpd hpm
      have h2p : 2 ≤ p := hp.two_le
      omega
  have hle : ∑ i ∈ Erdos1052.properUnitaryDivisors (p ^ (j + 1)), i ≤ 1 := by
    calc ∑ i ∈ Erdos1052.properUnitaryDivisors (p ^ (j + 1)), i
        ≤ ∑ i ∈ ({1} : Finset ℕ), i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; exact Nat.zero_le x)
      _ = 1 := by simp
  have hge : 2 ≤ p ^ (j + 1) := by
    have hpj : 1 ≤ p ^ j := pow_pos hp.pos j
    calc 2 = 2 * 1 := by ring
      _ ≤ p * p ^ j := Nat.mul_le_mul hp.two_le hpj
      _ = p ^ (j + 1) := by rw [pow_succ']
  omega

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H1_R3.H2 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hne1 : n ≠ 1 := by
    rintro rfl
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  constructor
  · by_contra h
    have hle : n.primeFactors.card ≤ 1 := by omega
    have hne0 : n.primeFactors.card ≠ 0 := by
      intro h0
      have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
      rw [Nat.primeFactors_eq_empty] at hempty
      rcases hempty with h | h <;> omega
    have h1 : n.primeFactors.card = 1 := by omega
    have hpw : IsPrimePow n := isPrimePow_iff_card_primeFactors_eq_one.mpr h1
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp hpw
    exact ne_prime_pow hp hn hpk.symm
  · intro hprime
    exact ne_prime_pow hprime hn (by rw [pow_one])
