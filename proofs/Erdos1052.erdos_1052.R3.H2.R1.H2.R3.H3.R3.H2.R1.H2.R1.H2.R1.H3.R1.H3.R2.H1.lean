import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2.H1 := by
  intro p q e hp hp2 _ _ hd
  letI : Fact p.Prime := ⟨hp⟩
  let k := e.factorization p
  let d := e / p ^ k
  have he : d * p ^ k = e := Nat.div_mul_cancel (Nat.ordProj_dvd e p)
  have hpow : (q ^ d) ^ (p ^ k) = q ^ e := by rw [← pow_mul, he]
  have hbase : p ∣ q ^ d + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [← hpow] at h
    push_cast at h ⊢
    simpa only [ZMod.pow_card_pow] using h
  have hunit : ¬ p ∣ q ^ d := by
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_right h).mp hbase)
  have hodd := hp.odd_of_ne_two hp2
  have lift := padicValNat.pow_add_pow hodd hbase hunit (hodd.pow (n := k))
  change (q ^ e + 1).factorization p = (q ^ d + 1).factorization p + k
  simpa only [one_pow, hpow, Nat.factorization_def _ hp, padicValNat.prime_pow] using lift
