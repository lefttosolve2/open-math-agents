import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro p q e hp hodd hq he hd
  let m := e / p ^ e.factorization p
  change (q ^ m + 1).factorization p ≤ _
  have hm : 0 < m := Nat.ordCompl_pos p he.ne'
  have hfree : ¬ p ∣ m := Nat.not_dvd_ordCompl hp he.ne'
  have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have hpow := dvd_pow h he.ne'
    have hone : p ∣ 1 := (Nat.dvd_add_iff_right hpow).mpr hd
    exact hp.not_dvd_one hone)
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  have hbase : 1 < q ^ (p - 1) := one_lt_pow₀ hq.one_lt hpos.ne'
  have hbig : 1 < (q ^ (p - 1)) ^ m := one_lt_pow₀ hbase hm.ne'
  have hfermat := Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp hc.symm)
  have hlte := padicValNat.pow_sub_pow (hp.odd_of_ne_two hodd) hbase hfermat
    (hp.coprime_iff_not_dvd.mp (hc.pow_right _)) hm.ne'
  simp only [one_pow, padicValNat.eq_zero_of_not_dvd hfree, add_zero] at hlte
  have hsquare : q ^ m + 1 ∣ (q ^ m) ^ 2 - 1 := by
    rw [show (q ^ m) ^ 2 - 1 = (q ^ m + 1) * (q ^ m - 1) by
      have h := Nat.pow_two_sub_pow_two (q ^ m) 1
      simpa [Nat.mul_comm] using h]
    exact dvd_mul_right _ _
  have hdiv := hsquare.trans (Nat.pow_sub_one_dvd_pow_sub_one (q ^ m)
    (even_iff_two_dvd.mp (hp.even_sub_one hodd)))
  rw [← pow_mul, Nat.mul_comm m, pow_mul] at hdiv
  have hle := (Nat.factorization_le_iff_dvd (by omega : q ^ m + 1 ≠ 0)
    (Nat.sub_ne_zero_of_lt hbig)).mpr hdiv p
  simpa only [Nat.factorization_def _ hp, hlte] using hle
