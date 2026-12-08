import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1 Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3.H2 := by
  intro n hn hnsq ha1 S hS hrat
  refine ⟨?_, ?_, ?_⟩
  · by_contra h0; apply hnsq; rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    exact h0 ⟨p, (hS p).mpr ⟨hp, by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two hn.2.ne' ((dvd_mul_right 2 2).trans hpp),
      sq p ▸ hpp.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))⟩⟩
  · intro p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp2 : p ≠ 2 := fun h =>
      Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self 2 (by omega))).mpr (h ▸ hd))
    have h2 : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_def n Nat.prime_two]; omega
    have hdn : p ∣ 2 * n := hd.trans <| by
      rw [← prod_eq_two_mul hn, add_comm, ← Nat.factorization_def n Nat.prime_two]
      exact dvd_prod_of_mem _ h2
    exact mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
      ⟨hp, ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).dvd_of_dvd_mul_left hdn, hn.2.ne'⟩⟩
  · have : 0 < ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
      prod_pos fun _ _ => by positivity
    nlinarith [show (0 : ℚ) < ((2 : ℚ) ^ padicValNat 2 n)⁻¹ by positivity]
