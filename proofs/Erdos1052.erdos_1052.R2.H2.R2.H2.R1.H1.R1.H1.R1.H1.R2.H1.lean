import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro c a S hc ha hS hEq
  have hA : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hB : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hP : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hP2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨p, hp, h2p⟩ := (Nat.prime_two.prime.dvd_finset_prod_iff _).mp h
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp h2p).symm
    apply (hS p hp).2
    rw [hp2]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  have hc2 : c.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by have := Nat.odd_iff.mp hc; omega)
  rw [← Finsupp.add_apply, ← Nat.factorization_mul hA hB, hEq,
    Nat.factorization_mul (by positivity) hP, Finsupp.add_apply, hP2,
    Nat.factorization_mul two_ne_zero (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply, hc2,
    Nat.Prime.factorization_self Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_two]
  simp
  omega
