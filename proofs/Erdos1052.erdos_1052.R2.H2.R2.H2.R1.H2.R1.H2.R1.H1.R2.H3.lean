import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R2

/-! Proof of Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R2.H3: exact 2-adic valuation balance and mod-4 surplus bound on (c, a, S). -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R2.H3 := by
  intro c a S hc ha hS hbal
  set b := 2 ^ a * c
  have hcpos : 0 < c := by obtain ⟨k, rfl⟩ := hc; omega
  have hbpos : 0 < b := Nat.mul_pos (pow_pos (by norm_num) a) hcpos
  have hPpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hS p hp).1.pos
  have h2notc : ¬ 2 ∣ c := by obtain ⟨k, rfl⟩ := hc; omega
  have h2notS : ∀ p ∈ S, p ≠ 2 := fun p hp h2 =>
    (hS p hp).2 (h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have h2mem : 2 ∈ b.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, hbpos.ne'⟩
  have hberase : b.primeFactors.erase 2 = c.primeFactors := by
    ext q
    simp only [Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq2, hq, hqd, _⟩
      refine ⟨hq, ?_, hcpos.ne'⟩
      rcases hq.dvd_mul.mp hqd with hpow | hc_d
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hpow)) hq2
      · exact hc_d
    · rintro ⟨hq, hqd, _⟩
      refine ⟨fun h2 => h2notc (h2 ▸ hqd), hq, dvd_mul_of_dvd_right hqd _, hbpos.ne'⟩
  have hbfac_c : ∀ q ∈ c.primeFactors, b.factorization q = c.factorization q := by
    intro q hq
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h2 => h2notc (h2 ▸ Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.factorization_mul (pow_ne_zero a (by norm_num)) hcpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_apply, if_neg hq2.symm, zero_add]
  have hbfac2 : b.factorization 2 = a := by
    rw [Nat.factorization_mul (pow_ne_zero a (by norm_num)) hcpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2notc, add_zero]
  have hPfac2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [(hS p hp).1.factorization, Finsupp.single_apply, if_neg (h2notS p hp)]
  have hsum_eq : (∑ p ∈ S, (1 + p).factorization 2) +
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) = a + 1 := by
    have hfac := congrArg (fun x => x.factorization 2) hbal
    have hu_ne : ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
    have hS1_ne : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
    rw [Nat.factorization_mul hu_ne hS1_ne, Finsupp.add_apply,
      Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply,
      Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by omega : 2 * b ≠ 0) hPpos.ne', Finsupp.add_apply,
      Nat.factorization_mul (by norm_num) hbpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hbfac2, hPfac2, add_zero] at hfac
    rw [← Finset.add_sum_erase b.primeFactors (fun p => (1 + p ^ b.factorization p).factorization 2) h2mem] at hfac
    have h2zero : (1 + 2 ^ b.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h
      have h2p : 2 ∣ 2 ^ b.factorization 2 := dvd_pow_self 2 (by omega)
      have := (Nat.dvd_add_left h2p).mp h
      omega
    rw [h2zero, zero_add, hberase] at hfac
    have hc_sum : (∑ q ∈ c.primeFactors, (1 + q ^ b.factorization q).factorization 2) =
        ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 :=
      Finset.sum_congr rfl fun q hq => by rw [hbfac_c q hq]
    rw [hc_sum] at hfac
    omega
  set F := S.filter (fun p => p % 4 = 3)
  have hS_term : ∀ p ∈ S, (if p ∈ F then 2 else 1) ≤ (1 + p).factorization 2 := by
    intro p hp
    have hpr := (hS p hp).1
    have hp2 := h2notS p hp
    split_ifs with hF
    · have hp4 : p % 4 = 3 := (Finset.mem_filter.mp hF).2
      have h4d : 2 ^ 2 ∣ 1 + p := by omega
      have hle := (Nat.factorization_le_iff_dvd (by norm_num) (by omega : 1 + p ≠ 0)).mpr h4d 2
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at hle
      exact hle
    · have h2d : 2 ∣ 1 + p := by
        rw [add_comm, ← even_iff_two_dvd]
        exact (hpr.odd_of_ne_two hp2).add_one
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2d
  have hc_term : ∀ q ∈ c.primeFactors, 1 ≤ (1 + q ^ c.factorization q).factorization 2 := by
    intro q hq
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h2 => h2notc (h2 ▸ Nat.dvd_of_mem_primeFactors hq)
    have h2d : 2 ∣ 1 + q ^ c.factorization q := by
      rw [add_comm, ← even_iff_two_dvd]
      exact (hq_pr.odd_of_ne_two hq2).pow.add_one
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2d
  have hS_le : S.card + F.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    have h1 := Finset.sum_le_sum hS_term
    have hrew : ∑ p ∈ S, (if p ∈ F then 2 else 1) = S.card + F.card := by
      have hsp : ∀ p ∈ S, (if p ∈ F then 2 else 1) = 1 + (if p ∈ F then 1 else 0) := by
        intro p _; split_ifs <;> omega
      rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      simp only [Nat.cast_id]
      rfl
    rwa [hrew] at h1
  have hc_le : c.primeFactors.card ≤ ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum hc_term
  exact ⟨hsum_eq, by omega⟩
