import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1
-- Credit: @AdrianNO1
-- H3 := ∀ a r : ℕ, 1 ≤ a → r.Prime → 3 ≤ r → r ∣ 2 ^ a + 1 →     2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧ r % 8 ≠ 7

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H3 := by
  intro a r ha hr hr3 hd
  have := Fact.mk hr
  have : Fact (2 < r) := ⟨by omega⟩
  have hr2 : r ≠ 2 := by omega
  have h2a : (2 : ZMod r) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hneg : (-1 : ZMod r) ≠ 1 := ZMod.neg_one_ne_one
  refine ⟨?_, ?_⟩
  · have h20 : (2 : ZMod r) ≠ 0 := by
      intro h
      rw [h, zero_pow (by omega)] at h2a
      exact one_ne_zero (neg_eq_zero.mp h2a.symm)
    have hd1 : orderOf (2 : ZMod r) ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one h20
    have hd2 : orderOf (2 : ZMod r) ∣ 2 * a :=
      orderOf_dvd_of_pow_eq_one (by rw [pow_mul', h2a]; norm_num)
    have hd3 : ¬ orderOf (2 : ZMod r) ∣ a := fun h =>
      hneg (h2a.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
    have ha0 : a ≠ 0 := by omega
    have hd0 : orderOf (2 : ZMod r) ≠ 0 := (Nat.pos_of_dvd_of_pos hd2 (by omega)).ne'
    refine dvd_trans ?_ hd1
    by_contra hc
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hd0] at hc
    apply hd3
    rw [← Nat.factorization_le_iff_dvd hd0 ha0]
    intro p
    have h2 := (Nat.factorization_le_iff_dvd hd0 (by omega)).mpr hd2 p
    rw [Nat.factorization_mul (by norm_num) ha0, Finsupp.add_apply] at h2
    by_cases hp : p = 2
    · subst hp
      omega
    · have hp' : (2 : ℕ) ≠ p := Ne.symm hp
      have : (2 : ℕ).factorization p = 0 := by
        simp [Nat.prime_two.factorization, hp']
      omega
  · intro h7
    have hsq2 : IsSquare (2 : ZMod r) := (ZMod.exists_sq_eq_two_iff hr2).mpr (Or.inr h7)
    have hsq : IsSquare (-1 : ZMod r) := by
      rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
      · exact ⟨2 ^ b, by rw [← h2a, hb, pow_add]⟩
      · obtain ⟨c, hc⟩ := hsq2
        refine ⟨2 ^ b * c, ?_⟩
        calc (-1 : ZMod r) = 2 ^ a := h2a.symm
          _ = (2 ^ b) ^ 2 * 2 := by rw [hb, pow_succ, pow_mul']
          _ = (2 ^ b) ^ 2 * (c * c) := by rw [← hc]
          _ = (2 ^ b * c) * (2 ^ b * c) := by ring
    have := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    omega

