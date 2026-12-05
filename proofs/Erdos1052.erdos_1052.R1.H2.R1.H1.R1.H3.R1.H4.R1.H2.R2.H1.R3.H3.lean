import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H1_R3
import Mathlib

/-!
# Prime powers are not unitary perfect

A proper unitary divisor of `p ^ k` must be `1`, so no `p ^ k` has unitary-divisor sum equal to itself.
-/

/-- A unitary perfect number is never a prime power.

Indeed, a proper unitary divisor `d` of `p ^ k` is a divisor `p ^ i` coprime to
`p ^ (k - i)`, which forces `i = 0` or `i = k`; the second is excluded by `d < p ^ k`.
So the only proper unitary divisor is `1`, whose sum is `1`, while `p ^ k ≥ 2` for
`k > 0`. The case `k = 0` gives `n = 1`, which is not unitary perfect. -/
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H1_R3.H3 := by
  intro n hn p k hp
  have hne1 : n ≠ 1 := by
    rintro rfl
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  rintro rfl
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
