import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R1
import Mathlib

/-!
# Unitary perfect numbers are even and have an odd prime factor

The chain of merged reductions proves that a unitary perfect number is even, and that a number with
no odd prime divisor is a power of two. Since no prime power is unitary perfect, an odd prime
factor must exist.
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
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R1.H2 := by
  intro n hn
  refine ⟨?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  · by_contra h
    push_neg at h
    have hno : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ n := by
      intro c hc hc2 hcd
      exact hc2 (h c (Nat.mem_primeFactors.mpr ⟨hc, hcd, hn.2.ne'⟩))
    obtain ⟨k, hk⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime hno
    exact ne_prime_pow Nat.prime_two hn hk
