import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1
-- Credit: @diesimones
-- H1 := ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ≠ 2 → n.factorization p = 1 →     p ∣ 2 ^ padicValNat 2 n + 1 → ¬ p ∣ padicValNat 2 n

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p hn hp hp2 hfp hdvd hpa
  have hF : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < n := hn.2
  have ha0 : 0 < padicValNat 2 n := by
    rcases Nat.eq_zero_or_pos (padicValNat 2 n) with h | h
    · rw [h] at hdvd
      norm_num at hdvd
      exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd) hp2
    · exact h
  have hseed :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.seed_dvd hn ha0
  obtain ⟨b, hb⟩ := hpa
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hb1 : p ∣ 2 ^ b + 1 := by
    have h0 : ((2 ^ padicValNat 2 n + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hpw : (2 : ZMod p) ^ padicValNat 2 n = (2 : ZMod p) ^ b := by
      rw [hb, mul_comm, pow_mul, ZMod.pow_card]
    push_cast at h0
    rw [hpw] at h0
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h0)
  have hnot : ¬ p ∣ 2 ^ b := fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have hlte := padicValNat.pow_add_pow (x := 2 ^ b) (y := 1) hodd (by simpa using hb1) hnot hodd
  have hv1 : 1 ≤ padicValNat p (2 ^ b + 1) := one_le_padicValNat_of_dvd (by positivity) hb1
  have hvp : padicValNat p p = 1 := padicValNat_self
  have hpow : (2 ^ b) ^ p + 1 ^ p = 2 ^ padicValNat 2 n + 1 := by
    rw [one_pow, ← pow_mul, hb, mul_comm]
  rw [hpow] at hlte
  have h2 : p ^ 2 ∣ 2 ^ padicValNat 2 n + 1 :=
    (padicValNat_dvd_iff_le (by positivity)).mpr (by omega)
  have h3 : p ^ 2 ∣ n := h2.trans hseed
  have h4 := (hp.pow_dvd_iff_le_factorization hpos.ne').mp h3
  omega
