import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2.H1 := by
  intro p e q _ he hq hq2 hdvd
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  push_cast at hz
  have hneg : (p : ZMod q) ^ e = -1 := by linear_combination hz
  let d := orderOf (p : ZMod q)
  have hd : d ∣ 2 * e := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [Nat.mul_comm, pow_mul, hneg]
    norm_num
  obtain ⟨t, ht⟩ := hd
  have hodd : Odd t := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k, rfl⟩
    have hek : e = d * k := by nlinarith [ht]
    have hone : (p : ZMod q) ^ e = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp ⟨k, hek⟩
    have hzero : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination hneg - hone
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).1 hzero)
    have := hq.two_le
    omega
  have htpos : 0 < t := by
    by_contra! h
    have : t = 0 := by omega
    simp [this] at ht
    omega
  have hdiv : t ∣ 2 * e := ⟨d, ht.trans (Nat.mul_comm _ _)⟩
  refine ⟨t, Nat.mem_divisors.mpr ⟨(Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hdiv, he.ne'⟩, hodd, ?_⟩
  change d = 2 * e / t
  rw [ht, Nat.mul_div_cancel _ htpos]
