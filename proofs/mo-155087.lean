import OMAStatements.S_mo_155087
import Mathlib
/-- Γ0(p)/Γ0(p²) coset bookkeeping in ZMod p; Φ g = (d², −d·c/p); AGL1 is metabelian and has p(p−1) elements; every element of SL2(F5) is an explicit commutator; genus formula by residues mod 12. -/
theorem OMA.solution : type_of% @OMA.S_mo_155087.main := by
  open OMA.S_mo_155087 in
  refine ⟨?_, ?_, ?_, ⟨⟨⟨0, 1, 4, 0, by decide⟩, fun h => by
    have := congrArg SL2F5.a h; exact absurd this (by decide)⟩, ?_⟩, ?_⟩
  · intro p hp
    haveI := Fact.mk hp
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    refine ⟨fun x => ⟨-(x.val : ℤ), by show -(p : ℤ) * (x.val : ℤ) = _; ring⟩, fun g hg => ?_⟩
    obtain ⟨c1, hc1⟩ := hg
    have hdet : (g.a : ZMod p) * g.d = 1 := by
      have := congrArg (Int.cast : ℤ → ZMod p) g.det_eq
      rw [hc1] at this; push_cast at this; simpa using this
    have key : ∀ x : ZMod p, InGamma0 (p * p) (SL2Z.mul (SL2Z.inv (leftCosetRep p x)) g) ↔
        x * g.a + c1 = 0 := by
      intro x
      show ((p * p : ℕ) : ℤ) ∣ (-(-(p : ℤ) * (x.val : ℤ))) * g.a + 1 * g.c ↔ _
      rw [hc1, show (-(-(p : ℤ) * (x.val : ℤ))) * g.a + 1 * ((p : ℤ) * c1) =
        (p : ℤ) * ((x.val : ℤ) * g.a + c1) by ring, Nat.cast_mul,
        Int.mul_dvd_mul_iff_left hp0, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp
    refine ⟨-(c1 : ZMod p) * g.d, (key _).2 ?_, fun y hy => ?_⟩
    · linear_combination (-(c1 : ZMod p)) * hdet
    · have := (key y).1 hy
      linear_combination (g.d : ZMod p) * this - y * hdet
  · intro p hp
    haveI := Fact.mk hp
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have det0 : ∀ g : SL2Z, InGamma0 p g → (g.a : ZMod p) * g.d = 1 := by
      intro g ⟨c1, hc1⟩
      have := congrArg (Int.cast : ℤ → ZMod p) g.det_eq
      rw [hc1] at this; push_cast at this; simpa using this
    have hdne : ∀ g : SL2Z, InGamma0 p g → (g.d : ZMod p) ≠ 0 := by
      intro g hg h; have := det0 g hg; rw [h, mul_zero] at this; exact zero_ne_one this
    have ext : ∀ u v : AGL1 p, (u.scale : ZMod p) = v.scale → u.shift = v.shift → u = v := by
      rintro ⟨a, b⟩ ⟨c, d⟩ h1 h2
      have h1' : a = c := Units.ext h1
      subst h1'
      have h2' : b = d := h2
      subst h2'
      rfl
    let Φ : SL2Z → AGL1 p := fun g => if h : (g.d : ZMod p) ≠ 0 then
      ⟨Units.mk0 ((g.d : ZMod p) ^ 2) (pow_ne_zero 2 h), -(g.d : ZMod p) * ((g.c / p : ℤ) : ZMod p)⟩
      else AGL1.one p
    have sc : ∀ g, InGamma0 p g → ((Φ g).scale : ZMod p) = (g.d : ZMod p) ^ 2 := by
      intro g hg; simp only [Φ, dif_pos (hdne g hg), Units.val_mk0]
    have sh : ∀ g, InGamma0 p g → (Φ g).shift = -(g.d : ZMod p) * ((g.c / p : ℤ) : ZMod p) := by
      intro g hg; simp only [Φ, dif_pos (hdne g hg)]
    have hone : InGamma0 p SL2Z.one := ⟨0, by show (0 : ℤ) = _; ring⟩
    have hmulG : ∀ g1 g2, InGamma0 p g1 → InGamma0 p g2 → InGamma0 p (SL2Z.mul g1 g2) := by
      rintro g1 g2 ⟨k1, h1⟩ ⟨k2, h2⟩
      exact ⟨k1 * g2.a + g1.d * k2, by show g1.c * g2.a + g1.d * g2.c = _; rw [h1, h2]; ring⟩
    refine ⟨Φ, ?_, fun g1 g2 hg1 hg2 => ?_, fun g hg x => ?_, fun g hg => ?_⟩
    · apply ext
      · rw [sc _ hone]; show ((1 : ℤ) : ZMod p) ^ 2 = ((1 : (ZMod p)ˣ) : ZMod p); simp
      · rw [sh _ hone]; show -((1 : ℤ) : ZMod p) * (((0 : ℤ) / p : ℤ) : ZMod p) = 0; simp
    · obtain ⟨k1, h1⟩ := hg1
      obtain ⟨k2, h2⟩ := hg2
      have hd2 := det0 g2 ⟨k2, h2⟩
      apply ext
      · rw [sc _ (hmulG _ _ ⟨k1, h1⟩ ⟨k2, h2⟩)]
        show _ = ((Φ g1).scale : ZMod p) * ((Φ g2).scale : ZMod p)
        rw [sc _ ⟨k1, h1⟩, sc _ ⟨k2, h2⟩]
        show ((g1.c * g2.b + g1.d * g2.d : ℤ) : ZMod p) ^ 2 = _
        rw [h1]; push_cast; simp; ring
      · rw [sh _ (hmulG _ _ ⟨k1, h1⟩ ⟨k2, h2⟩)]
        show _ = ((Φ g1).scale : ZMod p) * (Φ g2).shift + (Φ g1).shift
        rw [sc _ ⟨k1, h1⟩, sh _ ⟨k1, h1⟩, sh _ ⟨k2, h2⟩]
        show -((g1.c * g2.b + g1.d * g2.d : ℤ) : ZMod p) *
          (((g1.c * g2.a + g1.d * g2.c) / p : ℤ) : ZMod p) = _
        rw [h1, h2, show (p : ℤ) * k1 * g2.a + g1.d * ((p : ℤ) * k2) = p * (k1 * g2.a + g1.d * k2) by ring,
          Int.mul_ediv_cancel_left _ hp0, Int.mul_ediv_cancel_left _ hp0,
          Int.mul_ediv_cancel_left _ hp0]
        push_cast; simp
        linear_combination (-(g1.d : ZMod p) * k1) * hd2
    · obtain ⟨k, hk⟩ := hg
      have hd := det0 g ⟨k, hk⟩
      set y := AGL1.act (Φ g) x with hy
      have hy' : y = (g.d : ZMod p) ^ 2 * x + -(g.d : ZMod p) * k := by
        rw [hy]; show ((Φ g).scale : ZMod p) * x + (Φ g).shift = _
        rw [sc _ ⟨k, hk⟩, sh _ ⟨k, hk⟩, hk, Int.mul_ediv_cancel_left _ hp0]
      show ((p * p : ℕ) : ℤ) ∣ (-(-(p : ℤ) * (y.val : ℤ))) * (g.a * 1 + g.b * (-(p : ℤ) * (x.val : ℤ)))
        + 1 * (g.c * 1 + g.d * (-(p : ℤ) * (x.val : ℤ)))
      rw [hk, show (-(-(p : ℤ) * (y.val : ℤ))) * (g.a * 1 + g.b * (-(p : ℤ) * (x.val : ℤ)))
        + 1 * ((p : ℤ) * k * 1 + g.d * (-(p : ℤ) * (x.val : ℤ))) = (p : ℤ) *
          ((y.val : ℤ) * (g.a - g.b * p * x.val) + k - g.d * x.val) by ring, Nat.cast_mul,
        Int.mul_dvd_mul_iff_left hp0, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id, ZMod.natCast_self, mul_zero, zero_mul,
        sub_zero]
      rw [hy']
      linear_combination ((g.d : ZMod p) * x - k) * hd
    · obtain ⟨k, hk⟩ := hg
      have hd := det0 g ⟨k, hk⟩
      have hdn := hdne g ⟨k, hk⟩
      have hck : g.c / p = k := by rw [hk, Int.mul_ediv_cancel_left _ hp0]
      constructor
      · intro hΦ h hh
        have e1 := congrArg (fun u : AGL1 p => (u.scale : ZMod p)) hΦ
        have e2 := congrArg AGL1.shift hΦ
        try simp only at e1 e2
        rw [sc _ ⟨k, hk⟩] at e1
        rw [sh _ ⟨k, hk⟩, hck] at e2
        change _ = ((1 : (ZMod p)ˣ) : ZMod p) at e1
        change _ = (0 : ZMod p) at e2
        rw [Units.val_one] at e1
        have hk0 : (k : ZMod p) = 0 := by
          rcases mul_eq_zero.mp e2 with h | h
          · exact absurd (neg_eq_zero.mp h) hdn
          · exact h
        have had : ((g.d - g.a : ℤ) : ZMod p) = 0 := by
          push_cast; linear_combination (-(g.d : ZMod p)) * hd + (g.a : ZMod p) * e1
        obtain ⟨k', hk'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hk0
        obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 had
        obtain ⟨γ', hγ⟩ := hh
        refine ⟨γ' * h.a * m - g.b * γ' ^ 2 + k' * h.a ^ 2, ?_⟩
        show (-h.c) * (g.a * h.a + g.b * h.c) + h.a * (g.c * h.a + g.d * h.c) = _
        rw [show g.d = g.a + p * m by linarith, hγ, hk, hk']
        push_cast; ring
      · intro H
        have H1 := H SL2Z.one hone
        have hc2 : ((p * p : ℕ) : ℤ) ∣ g.c := by
          have : (SL2Z.mul (SL2Z.inv SL2Z.one) (SL2Z.mul g SL2Z.one)).c = g.c := by
            show (-0) * (g.a * 1 + g.b * 0) + 1 * (g.c * 1 + g.d * 0) = g.c; ring
          rw [InGamma0, this] at H1; exact H1
        let h1 : SL2Z := ⟨1, 0, p, 1, by ring⟩
        have H2 := H h1 ⟨1, by show (p : ℤ) = _; ring⟩
        have e : (SL2Z.mul (SL2Z.inv h1) (SL2Z.mul g h1)).c =
            (p : ℤ) * (g.d - g.a) - g.b * (p * p) + g.c := by
          show (-(p : ℤ)) * (g.a * 1 + g.b * p) + 1 * (g.c * 1 + g.d * p) = _; ring
        rw [InGamma0, e] at H2
        have h3 : ((p * p : ℕ) : ℤ) ∣ (p : ℤ) * (g.d - g.a) := by
          have := dvd_sub (dvd_add H2 (Dvd.intro (g.b) (by push_cast; ring) :
            ((p * p : ℕ) : ℤ) ∣ g.b * (p * p))) hc2
          rwa [show (p : ℤ) * (g.d - g.a) - g.b * (p * p) + g.c + g.b * (p * p) - g.c =
            p * (g.d - g.a) by ring] at this
        rw [Nat.cast_mul, Int.mul_dvd_mul_iff_left hp0] at h3
        have had : (g.d : ZMod p) = g.a := by
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h3
          push_cast at this; linear_combination this
        rw [Nat.cast_mul] at hc2
        obtain ⟨k', hk'⟩ := hc2
        have hk0 : (k : ZMod p) = 0 := by
          have : (p : ℤ) * k = p * (p * k') := by rw [← hk, hk']; ring
          rw [mul_right_inj' hp0] at this
          rw [this]; push_cast; simp
        apply ext
        · rw [sc _ ⟨k, hk⟩]
          show _ = ((1 : (ZMod p)ˣ) : ZMod p)
          rw [Units.val_one, sq]; nth_rewrite 1 [had]; exact hd
        · rw [sh _ ⟨k, hk⟩, hck, hk0, mul_zero]; rfl
  · intro p hp
    haveI := Fact.mk hp
    have ext : ∀ u v : AGL1 p, u.scale = v.scale → u.shift = v.shift → u = v := by
      rintro ⟨a, b⟩ ⟨c, d⟩ h1 h2
      have h1' : a = c := h1
      subst h1'
      have h2' : b = d := h2
      subst h2'
      rfl
    have csc : ∀ g h : AGL1 p, (AGL1.comm g h).scale = 1 := by
      intro g h
      show g.scale * h.scale * (g.scale⁻¹ * h.scale⁻¹) = 1
      rw [mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel, mul_one]
    refine ⟨csc, fun g₁ h₁ g₂ h₂ => ?_, ?_⟩
    · have hu := csc g₁ h₁
      have hv := csc g₂ h₂
      apply ext
      · exact csc _ _
      · show ((AGL1.comm g₁ h₁).scale * (AGL1.comm g₂ h₂).scale : (ZMod p)ˣ) *
            (((AGL1.comm g₁ h₁).scale⁻¹ : (ZMod p)ˣ) * (-(((AGL1.comm g₂ h₂).scale⁻¹ : (ZMod p)ˣ) :
              ZMod p) * (AGL1.comm g₂ h₂).shift) + (-(((AGL1.comm g₁ h₁).scale⁻¹ : (ZMod p)ˣ) :
              ZMod p) * (AGL1.comm g₁ h₁).shift)) +
            (((AGL1.comm g₁ h₁).scale : ZMod p) * (AGL1.comm g₂ h₂).shift +
              (AGL1.comm g₁ h₁).shift) = 0
        rw [hu, hv]
        simp
        ring
    · let e : AGL1 p ≃ (ZMod p)ˣ × ZMod p :=
        ⟨fun g => (g.scale, g.shift), fun x => ⟨x.1, x.2⟩, fun g => rfl, fun x => rfl⟩
      letI : Fintype (AGL1 p) := Fintype.ofEquiv _ e.symm
      have hcard : Fintype.card (AGL1 p) = p * (p - 1) := by
        rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card_units_eq_totient,
          Nat.totient_prime hp, ZMod.card]
        ring
      exact ⟨Fintype.equivFinOfCardEq hcard, Equiv.bijective _⟩
  · intro H hc _ g
    rcases g with ⟨a, b, c, d, h⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
    all_goals first | exact absurd h (by decide) | skip
    · exact hc ⟨0, 2, 2, 0, by decide⟩ ⟨1, 4, 3, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 2, by decide⟩ ⟨0, 2, 2, 3, by decide⟩
    · exact hc ⟨0, 2, 2, 0, by decide⟩ ⟨1, 2, 4, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 2, by decide⟩ ⟨0, 1, 4, 1, by decide⟩
    · exact hc ⟨0, 2, 2, 0, by decide⟩ ⟨0, 1, 4, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨1, 3, 4, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨0, 1, 4, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨1, 1, 1, 2, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨2, 2, 3, 1, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨0, 2, 2, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨1, 2, 1, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨0, 1, 4, 2, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨1, 1, 3, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨2, 2, 4, 2, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨0, 2, 2, 1, by decide⟩
    · exact hc ⟨0, 2, 2, 0, by decide⟩ ⟨1, 1, 2, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 3, by decide⟩ ⟨0, 2, 2, 2, by decide⟩
    · exact hc ⟨0, 2, 2, 0, by decide⟩ ⟨1, 2, 3, 2, by decide⟩
    · exact hc ⟨0, 1, 4, 3, by decide⟩ ⟨0, 1, 4, 4, by decide⟩
    · exact hc ⟨0, 2, 2, 0, by decide⟩ ⟨0, 1, 4, 1, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨0, 1, 4, 0, by decide⟩
    · exact hc ⟨1, 0, 3, 1, by decide⟩ ⟨2, 0, 0, 3, by decide⟩
    · exact hc ⟨1, 0, 1, 1, by decide⟩ ⟨2, 0, 0, 3, by decide⟩
    · exact hc ⟨1, 0, 4, 1, by decide⟩ ⟨2, 0, 0, 3, by decide⟩
    · exact hc ⟨1, 0, 2, 1, by decide⟩ ⟨2, 0, 0, 3, by decide⟩
    · exact hc ⟨1, 3, 0, 1, by decide⟩ ⟨2, 0, 0, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨1, 1, 4, 0, by decide⟩
    · exact hc ⟨1, 3, 1, 4, by decide⟩ ⟨1, 1, 2, 3, by decide⟩
    · exact hc ⟨1, 2, 2, 0, by decide⟩ ⟨0, 1, 4, 1, by decide⟩
    · exact hc ⟨0, 2, 2, 0, by decide⟩ ⟨1, 4, 0, 1, by decide⟩
    · exact hc ⟨1, 1, 0, 1, by decide⟩ ⟨2, 0, 0, 3, by decide⟩
    · exact hc ⟨1, 1, 3, 4, by decide⟩ ⟨1, 2, 1, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨1, 3, 0, 1, by decide⟩
    · exact hc ⟨0, 2, 2, 0, by decide⟩ ⟨1, 2, 2, 0, by decide⟩
    · exact hc ⟨1, 1, 2, 3, by decide⟩ ⟨0, 1, 4, 1, by decide⟩
    · exact hc ⟨1, 4, 0, 1, by decide⟩ ⟨2, 0, 0, 3, by decide⟩
    · exact hc ⟨1, 1, 4, 0, by decide⟩ ⟨0, 2, 2, 4, by decide⟩
    · exact hc ⟨0, 2, 2, 0, by decide⟩ ⟨1, 2, 0, 1, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨1, 2, 0, 1, by decide⟩
    · exact hc ⟨1, 4, 2, 4, by decide⟩ ⟨1, 3, 4, 3, by decide⟩
    · exact hc ⟨1, 2, 0, 1, by decide⟩ ⟨2, 0, 0, 3, by decide⟩
    · exact hc ⟨0, 2, 2, 0, by decide⟩ ⟨1, 1, 0, 1, by decide⟩
    · exact hc ⟨1, 1, 4, 0, by decide⟩ ⟨0, 2, 2, 1, by decide⟩
    · exact hc ⟨1, 2, 4, 4, by decide⟩ ⟨1, 4, 3, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨1, 1, 0, 1, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨2, 2, 1, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 1, by decide⟩ ⟨1, 1, 3, 4, by decide⟩
    · exact hc ⟨0, 2, 2, 4, by decide⟩ ⟨1, 3, 1, 4, by decide⟩
    · exact hc ⟨0, 2, 2, 1, by decide⟩ ⟨1, 1, 2, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 4, by decide⟩ ⟨1, 2, 1, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 4, by decide⟩ ⟨0, 2, 2, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨0, 1, 4, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 1, by decide⟩ ⟨1, 1, 1, 2, by decide⟩
    · exact hc ⟨1, 2, 4, 4, by decide⟩ ⟨1, 3, 1, 4, by decide⟩
    · exact hc ⟨0, 2, 2, 0, by decide⟩ ⟨1, 4, 2, 4, by decide⟩
    · exact hc ⟨0, 2, 2, 4, by decide⟩ ⟨0, 1, 4, 1, by decide⟩
    · exact hc ⟨0, 1, 4, 4, by decide⟩ ⟨0, 1, 4, 2, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨1, 3, 1, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 1, by decide⟩ ⟨0, 2, 2, 2, by decide⟩
    · exact hc ⟨1, 1, 3, 4, by decide⟩ ⟨2, 0, 0, 3, by decide⟩
    · exact hc ⟨0, 2, 2, 1, by decide⟩ ⟨0, 1, 4, 4, by decide⟩
    · exact hc ⟨1, 1, 3, 4, by decide⟩ ⟨1, 4, 2, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 4, by decide⟩ ⟨0, 2, 2, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨1, 2, 4, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 1, by decide⟩ ⟨0, 1, 4, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 1, by decide⟩ ⟨0, 2, 2, 1, by decide⟩
    · exact hc ⟨0, 2, 2, 0, by decide⟩ ⟨1, 1, 3, 4, by decide⟩
    · exact hc ⟨1, 2, 4, 4, by decide⟩ ⟨2, 0, 0, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 4, by decide⟩ ⟨1, 2, 3, 2, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨0, 1, 4, 1, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨1, 1, 2, 3, by decide⟩
    · exact hc ⟨0, 2, 2, 1, by decide⟩ ⟨1, 4, 2, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 1, by decide⟩ ⟨1, 2, 4, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 4, by decide⟩ ⟨1, 3, 1, 4, by decide⟩
    · exact hc ⟨0, 2, 2, 4, by decide⟩ ⟨1, 1, 3, 4, by decide⟩
    · exact hc ⟨0, 2, 2, 1, by decide⟩ ⟨0, 1, 4, 1, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨0, 2, 2, 2, by decide⟩
    · exact hc ⟨1, 2, 4, 4, by decide⟩ ⟨2, 0, 1, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 1, by decide⟩ ⟨1, 2, 1, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 4, by decide⟩ ⟨0, 1, 4, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 4, by decide⟩ ⟨0, 2, 2, 1, by decide⟩
    · exact hc ⟨1, 3, 4, 3, by decide⟩ ⟨1, 4, 2, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨1, 3, 2, 2, by decide⟩
    · exact hc ⟨0, 2, 2, 0, by decide⟩ ⟨0, 1, 4, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 1, by decide⟩ ⟨0, 1, 4, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 1, by decide⟩ ⟨0, 2, 2, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 4, by decide⟩ ⟨0, 1, 4, 1, by decide⟩
    · exact hc ⟨0, 2, 2, 0, by decide⟩ ⟨0, 1, 4, 2, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨1, 2, 3, 2, by decide⟩
    · exact hc ⟨1, 1, 3, 4, by decide⟩ ⟨2, 0, 2, 3, by decide⟩
    · exact hc ⟨0, 2, 2, 4, by decide⟩ ⟨0, 1, 4, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 1, by decide⟩ ⟨0, 1, 4, 2, by decide⟩
    · exact hc ⟨0, 1, 4, 4, by decide⟩ ⟨1, 3, 4, 3, by decide⟩
    · exact hc ⟨1, 1, 2, 3, by decide⟩ ⟨1, 3, 1, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨0, 2, 2, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨0, 2, 2, 0, by decide⟩
    · exact hc ⟨0, 1, 4, 2, by decide⟩ ⟨0, 2, 2, 1, by decide⟩
    · exact hc ⟨0, 1, 4, 4, by decide⟩ ⟨0, 2, 2, 2, by decide⟩
    · exact hc ⟨0, 1, 4, 1, by decide⟩ ⟨0, 2, 2, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 3, by decide⟩ ⟨0, 2, 2, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 3, by decide⟩ ⟨0, 1, 4, 2, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨2, 2, 2, 0, by decide⟩
    · exact hc ⟨0, 1, 4, 2, by decide⟩ ⟨2, 3, 0, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 4, by decide⟩ ⟨1, 3, 3, 0, by decide⟩
    · exact hc ⟨0, 1, 4, 1, by decide⟩ ⟨0, 2, 2, 0, by decide⟩
    · exact hc ⟨0, 1, 4, 1, by decide⟩ ⟨1, 2, 3, 2, by decide⟩
    · exact hc ⟨0, 1, 4, 3, by decide⟩ ⟨0, 1, 4, 1, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨1, 3, 3, 0, by decide⟩
    · exact hc ⟨0, 1, 4, 2, by decide⟩ ⟨0, 2, 2, 0, by decide⟩
    · exact hc ⟨0, 1, 4, 4, by decide⟩ ⟨1, 2, 2, 0, by decide⟩
    · exact hc ⟨0, 1, 4, 4, by decide⟩ ⟨1, 3, 2, 2, by decide⟩
    · exact hc ⟨0, 1, 4, 1, by decide⟩ ⟨1, 1, 2, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 3, by decide⟩ ⟨0, 2, 2, 0, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨1, 2, 2, 0, by decide⟩
    · exact hc ⟨0, 1, 4, 2, by decide⟩ ⟨0, 1, 4, 4, by decide⟩
    · exact hc ⟨0, 1, 4, 2, by decide⟩ ⟨0, 1, 4, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 4, by decide⟩ ⟨0, 2, 2, 0, by decide⟩
    · exact hc ⟨0, 1, 4, 1, by decide⟩ ⟨1, 2, 2, 0, by decide⟩
    · exact hc ⟨0, 1, 4, 3, by decide⟩ ⟨2, 2, 0, 3, by decide⟩
    · exact hc ⟨0, 1, 4, 0, by decide⟩ ⟨2, 2, 0, 3, by decide⟩
  · intro p hp
    have h2 := hp.two_le
    unfold genusX0Prime
    constructor
    · intro h
      split_ifs at h with h1 h2 h3 h4 <;> try omega
      · have : p ≤ 10 := by omega
        interval_cases p <;> first | omega | exact absurd hp (by norm_num)
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide
