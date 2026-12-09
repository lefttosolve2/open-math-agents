import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R41

/-! Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R41.H3. The unitary divisor sum of `n` is
`∏ (1 + p ^ a)` over the prime powers `p ^ a ∥ n` (`sum_udiv_eq_prod` of reduction R1), so the
largest prime factor `P` of a unitary perfect number divides one factor `1 + q ^ a`. -/

open OMA.R_Erdos1052_erdos_1052_R1 in
theorem OMAn_large (n P : ℕ) (hup : Erdos1052.IsUnitaryPerfect n) (hP : P ∈ n.primeFactors)
    (hmax : ∀ q ∈ n.primeFactors, q ≤ P) :
    P ∣ 2 ^ padicValNat 2 n + 1 ∨ ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r ∧
      P ∣ 1 + r ^ n.factorization r := by
  obtain ⟨hn, hs⟩ := sum_udiv_of_isUnitaryPerfect hup
  have h := (sum_udiv_eq_prod hn.ne').symm.trans hs
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPn : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  have hP2n : P ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [h]
    exact Dvd.dvd.mul_left hPn 2
  obtain ⟨q, hq, hPq0⟩ := (Prime.dvd_finset_prod_iff (Nat.Prime.prime hPp) _).1 hP2n
  have hPq : P ∣ 1 + q ^ n.factorization q := hPq0
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  by_cases hq2 : q = 2
  · left
    rw [hq2] at hPq
    rw [← Nat.factorization_def n Nat.prime_two, add_comm]
    exact hPq
  · right
    have hv1 : 1 ≤ n.factorization q :=
      (Nat.Prime.dvd_iff_one_le_factorization hqp hn.ne').1 (Nat.dvd_of_mem_primeFactors hq)
    by_cases hv2 : 2 ≤ n.factorization q
    · exact ⟨q, hq, hq2, hv2, hPq⟩
    · exfalso
      have hv : n.factorization q = 1 := by omega
      rw [hv, pow_one] at hPq
      have hle : P ≤ 1 + q := Nat.le_of_dvd (by omega) hPq
      have hqP := hmax q hq
      have hqodd : Odd q := hqp.odd_of_ne_two hq2
      have hq2le := hqp.two_le
      rcases Nat.lt_or_ge q P with hlt | hge
      · have hPeven : 2 ∣ P := by
          rcases hqodd with ⟨k, hk⟩
          exact ⟨k + 1, by omega⟩
        have hP2 : 2 = P := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hPp).1 hPeven
        omega
      · have hPq' : P = q := by omega
        rw [hPq'] at hPq
        have hq1' := Nat.le_of_dvd (by norm_num) ((Nat.dvd_add_left (dvd_refl q)).1 hPq)
        omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R41.H3 := by
  intro n P h hP hmax
  exact OMAn_large n P h hP hmax
