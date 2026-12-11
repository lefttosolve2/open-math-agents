import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1.H1 := by
  refine ⟨fun q a₁ hq hq2 hd => ?_, fun p X m hp hp2 _ hd hm => ?_⟩
  · have : Fact q.Prime := ⟨hq⟩
    have conv : ∀ a, q ∣ 2 ^ a + 1 ↔ (2 : ZMod q) ^ a = -1 := fun a => by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; exact add_eq_zero_iff_eq_neg
    have hne : (1 : ZMod q) ≠ -1 := fun h => by
      have h2 : ((2 : ℕ) : ZMod q) = 0 := by
        rw [show ((2 : ℕ) : ZMod q) = 1 + 1 by norm_num]; exact add_eq_zero_iff_eq_neg.mpr h
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp h2)
      have := hq.two_le; omega
    have h1 := (conv a₁).mp hd
    have ha₁ : a₁ ≠ 0 := fun h => hne (by simpa [h] using h1)
    have hdvd : orderOf (2 : ZMod q) ∣ 2 * a₁ :=
      orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, h1]; norm_num)
    have hnd : ¬ orderOf (2 : ZMod q) ∣ a₁ := fun h => hne (h1 ▸ orderOf_dvd_iff_pow_eq_one.mp h).symm
    have ho0 : orderOf (2 : ZMod q) ≠ 0 := fun h => by simp [h, ha₁] at hdvd
    obtain ⟨d, hod⟩ : Even (orderOf (2 : ZMod q)) :=
      (Nat.even_or_odd _).resolve_right fun ho => hnd <|
        (Nat.Coprime.dvd_mul_left (Nat.prime_two.coprime_iff_not_dvd.mpr
          (by rw [Nat.odd_iff] at ho; omega)).symm).mp hdvd
    have hpo := pow_orderOf_eq_one (2 : ZMod q)
    have hdm : (2 : ZMod q) ^ d = -1 :=
      (mul_self_eq_one_iff.mp (by rw [← pow_add, ← hod]; exact hpo)).resolve_left fun h => by
        have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h); omega
    refine ⟨d, by omega, (conv d).mpr hdm, fun a => (conv a).trans ⟨fun ha => ?_,
      fun ⟨m, hm, hmeq⟩ => by rw [hmeq, pow_mul, hdm, hm.neg_one_pow]⟩⟩
    obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one (show (2 : ZMod q) ^ (2 * a) = 1 by rw [mul_comm, pow_mul, ha]; norm_num)
    have hac : a = d * c := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [hc, hod]; ring)
    refine ⟨c, (Nat.even_or_odd c).resolve_left fun ⟨k, hk⟩ => hne ?_, hac⟩
    rw [← ha, hac, hk, show d * (k + k) = (d + d) * k by ring, pow_mul, ← hod, hpo, one_pow]
  · have : Fact p.Prime := ⟨hp⟩
    have hx : ¬ p ∣ X := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hd)
    simpa [Nat.factorization_def _ hp] using
      padicValNat.pow_add_pow (p := p) (x := X) (y := 1) (hp.odd_of_ne_two hp2) hd hx hm
