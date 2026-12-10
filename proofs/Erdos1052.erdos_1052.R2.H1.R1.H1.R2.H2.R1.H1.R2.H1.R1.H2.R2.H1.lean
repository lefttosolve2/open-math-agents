import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R2
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R2.H1 := by
  intro n hn
  have hn0 := hn.2.ne'
  have two_mem : 2 ∈ n.primeFactors := by
    by_cases small : n.factorization 2 < 5
    · apply Nat.mem_primeFactors.mpr
      refine ⟨Nat.prime_two, ?_, hn0⟩
      rcases small_two_exponent hn small with rfl | rfl | rfl <;> decide
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
  have epos : n.factorization 2 ≠ 0 := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff] at two_mem
  have factor : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← (sum_udiv_of_isUnitaryPerfect hn).2, sum_udiv_eq_prod hn0]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) two_mem
  have oddF : Odd (1 + 2 ^ n.factorization 2) := by
    rw [Nat.add_comm]
    exact (even_two.pow_of_ne_zero epos).add_one
  have cop := Nat.coprime_two_right.mpr oddF
  have divides := cop.dvd_of_dvd_mul_left factor
  constructor
  · apply (cop.pow_right (n.factorization 2)).dvd_of_dvd_mul_left
    rwa [Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]
  · intro r prime hr
    refine Finset.mem_erase.mpr ⟨?_, Nat.mem_primeFactors.mpr ⟨prime, hr.trans divides, hn0⟩⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr oddF) (even_iff_two_dvd.mpr hr)

