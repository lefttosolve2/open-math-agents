import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R2.H1 := by
  intro p a hp hm hd
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (2 < p) := ⟨by omega⟩
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
  push_cast at hz
  have ha : (2 : ZMod p)^a = -1 := by linear_combination hz
  have hs := legendreSym.eq_pow p (2 : ℤ)
  rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight p, hm] at hs
  have hc : ZMod.χ₈ ((5 : ℕ) : ZMod 8) = -1 := by decide
  rw [hc] at hs
  have he : (2 : ZMod p)^(p/2) = -1 := by simpa using hs.symm
  have hev : Even (p/2) := ⟨p/4, by omega⟩
  have hodd : Odd (p/4) := ⟨p/8, by omega⟩
  have hswap (x y : ℕ) : ((2 : ZMod p)^x)^y = ((2 : ZMod p)^y)^x := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have h := hswap a (p/2)
  rw [ha, he, hev.neg_one_pow] at h
  obtain ⟨b, hb⟩ := (neg_one_pow_eq_one_iff_even ZMod.neg_one_ne_one).mp h.symm
  have h' : ((2 : ZMod p)^a)^(p/4) = ((2 : ZMod p)^(p/2))^b := by
    rw [← pow_mul, ← pow_mul, hb, show p/2 = p/4 + p/4 by omega]
    ring_nf
  rw [ha, he, hodd.neg_one_pow] at h'
  obtain ⟨t, ht⟩ := (neg_one_pow_eq_neg_one_iff_odd ZMod.neg_one_ne_one).mp h'.symm
  exact ⟨t, by omega⟩
