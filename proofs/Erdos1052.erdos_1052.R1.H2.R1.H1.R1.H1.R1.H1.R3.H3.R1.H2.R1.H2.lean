import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1

/-! Prime divisors of `2 ^ v_2(n) + 1` for even positive `v_2(n)` are simple prime factors `> 3` of `n`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1.H2 := by
  intro n hn hiff heven hpos2 q hq hqdvd
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne', hsum]
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2dvdn : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvdn, hpos.ne'⟩
  have hfac_dvd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hprod, ← ha, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hq2n : q ∣ 2 * n := hqdvd.trans hfac_dvd
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hev : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 hpos2.ne'
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right hev).mp hqdvd
    norm_num at h1
  have hq3 : q ≠ 3 := by
    rintro rfl
    obtain ⟨k, hk⟩ := heven
    have hpow : 2 ^ padicValNat 2 n % 3 = 1 := by
      rw [hk, show k + k = 2 * k by omega, pow_mul, Nat.pow_mod]
      simp
    have h0 := Nat.mod_eq_zero_of_dvd hqdvd
    rw [Nat.add_mod, hpow] at h0
    omega
  have hq_gt3 : 3 < q := by
    have hge2 := hq.two_le
    omega
  have hqn : q ∣ n :=
    (hq.coprime_iff_not_dvd.mpr fun h =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).dvd_of_dvd_mul_left hq2n
  have hfac1 : n.factorization q = 1 := by
    have hfp := hq.factorization_pos_of_dvd hpos.ne' hqn
    have hnot2 : ¬ 2 ≤ n.factorization q := fun h2 =>
      hq3 ((hiff q).mp ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hpos.ne').mpr h2⟩)
    omega
  exact ⟨hqn, hq_gt3, hfac1⟩
