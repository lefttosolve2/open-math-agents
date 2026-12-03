import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1.H3 := by
  intro p a hp hlarge hd hq
  letI : Fact p.Prime := ⟨hp⟩
  let q := ordCompl[2] (1 + p)
  let e := (1 + p).factorization 2
  have he : 2 ^ e * q = 1 + p := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  change q % 3 = 1 at hq
  have hthree : ¬ 3 ∣ p := fun h => by
    have := hp.eq_one_or_self_of_dvd 3 h
    omega
  have hsmall : e < 3 := by
    by_contra! h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk, pow_add, Nat.mul_assoc] at he
    norm_num at he
    have h8 : p % 8 = 7 := by omega
    have hs := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 (Or.inr h8)
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at hz
    have hn : (2 : ZMod p) ^ a = -1 := by linear_combination hz
    have hs' := hs.pow a
    rw [hn] at hs'
    have := ZMod.exists_sq_eq_neg_one_iff.mp hs'
    omega
  interval_cases e <;> norm_num at he <;> omega
