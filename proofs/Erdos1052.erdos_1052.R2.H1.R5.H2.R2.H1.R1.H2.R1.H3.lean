import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H2_R1.H3 := by
  intro p q a hp hp2 hq hd
  have : Fact p.Prime := ⟨hp⟩
  have ha : a ≠ 0 := by
    rintro rfl
    norm_num at hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hnq : ¬ p ∣ q := by
    intro h
    have hpow := dvd_pow h ha
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_left hpow).mpr hd
    exact hp.not_dvd_one h1
  have hbase : 1 < q ^ (p - 1) :=
    one_lt_pow₀ hq.one_lt (by have := hp.two_le; omega)
  have hlarge : 1 < (q ^ (p - 1)) ^ a := one_lt_pow₀ hbase ha
  have hdlarge : 1 + q ^ a ∣ (q ^ (p - 1)) ^ a - 1 := by
    let m := 1 + q ^ a
    change m ∣ _
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_sub (by omega : 1 ≤ (q ^ (p - 1)) ^ a), Nat.cast_one,
      ← pow_mul, Nat.mul_comm, pow_mul, Nat.cast_pow]
    have hzero : (1 : ZMod m) + ↑(q ^ a) = 0 := by
      rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add]
      exact ZMod.natCast_self m
    have hneg : ((q ^ a : ℕ) : ZMod m) = -1 := by linear_combination hzero
    rw [hneg, (hp.even_sub_one hp2).neg_one_pow, sub_self]
  have hfermat : p ∣ q ^ (p - 1) - 1 := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card hp (hp.coprime_iff_not_dvd.mpr hnq).symm)
  have hlift := padicValNat.pow_sub_pow (hp.odd_of_ne_two hp2) hbase hfermat
    (fun h => hnq (hp.dvd_of_dvd_pow h)) ha
  have hle := (Nat.factorization_le_iff_dvd (by positivity) (by omega)).mpr hdlarge p
  simp only [Nat.factorization_def _ hp, one_pow] at hle hlift ⊢
  exact hle.trans_eq hlift
