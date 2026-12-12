import OMAStatements.S_mo_155087
import Mathlib

/-!
Part 1: the c-entry of `L_x⁻¹ g` is `p (x a + c')`, and `a` is a unit mod `p`.
Part 2: `Φ g = (d², -c' d)` mod `p` (with `g.c = p c'`), checked by direct computation.
Part 3: commutators in `AGL_1` have scale `1`, translations commute; cardinality via units.
Part 4: elementary matrices are commutators with `diag(2,3)`, and they generate `SL_2(F_5)`.
Part 5: case analysis on `p < 25`.
-/

open OMA.S_mo_155087 in
theorem OMA.solution : type_of% @OMA.S_mo_155087.main := by
  have extZ : ∀ g h : SL2Z, g.a = h.a → g.b = h.b → g.c = h.c → g.d = h.d → g = h := by
    rintro ⟨a, b, c, d, _⟩ ⟨a', b', c', d', _⟩ h1 h2 h3 h4
    rw [SL2Z.mk.injEq]
    exact ⟨h1, h2, h3, h4⟩
  have extA : ∀ (p : ℕ) (g h : AGL1 p), g.scale = h.scale → g.shift = h.shift → g = h := by
    rintro p ⟨s1, t1⟩ ⟨s2, t2⟩ h1 h2
    rw [AGL1.mk.injEq]
    exact ⟨h1, h2⟩
  -- common facts for a prime p
  have keyc : ∀ (p : ℕ), Nat.Prime p → ∀ (h : SL2Z) (z : ℤ), h.c = p * z →
      (InGamma0 (p * p) h ↔ (z : ZMod p) = 0) := by
    intro p hp h z hz
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    unfold InGamma0
    rw [hz, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact mul_dvd_mul_iff_left hp0
  have hdet : ∀ (p : ℕ) (g : SL2Z), InGamma0 p g → ((g.a : ZMod p) * g.d = 1 ∧ (g.c : ZMod p) = 0) := by
    intro p g hg
    have hc : (g.c : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hg
    have h1 : ((g.a * g.d - g.b * g.c : ℤ) : ZMod p) = 1 := by rw [g.det_eq]; simp
    push_cast at h1
    refine ⟨?_, hc⟩
    linear_combination h1 + (g.b : ZMod p) * hc
  have hv : ∀ (p : ℕ) [NeZero p] (y : ZMod p), (((y.val : ℕ) : ℤ) : ZMod p) = y := by
    intro p _ y
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨fun x => ⟨-((x.val : ℕ) : ℤ), by simp only [leftCosetRep]; ring⟩, ?_⟩
    intro g hg
    obtain ⟨c', hc'⟩ := hg
    obtain ⟨had, -⟩ := hdet p g ⟨c', hc'⟩
    have hk : ∀ x : ZMod p, (InGamma0 (p * p) (SL2Z.mul (SL2Z.inv (leftCosetRep p x)) g) ↔
        x * (g.a : ZMod p) + (c' : ZMod p) = 0) := by
      intro x
      rw [keyc p hp _ (((x.val : ℕ) : ℤ) * g.a + c')
        (by simp only [SL2Z.mul, SL2Z.inv, leftCosetRep]; rw [hc']; ring)]
      push_cast
      rw [ZMod.natCast_zmod_val]
    refine ⟨-(c' : ZMod p) * g.d, (hk _).mpr ?_, ?_⟩
    · linear_combination (-(c' : ZMod p)) * had
    · intro y hy
      rw [hk] at hy
      linear_combination (g.d : ZMod p) * hy - y * had
  · -- Part 2
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    let Φ : SL2Z → AGL1 p := fun g => if h : (g.d : ZMod p) ≠ 0 then
      ⟨Units.mk0 ((g.d : ZMod p) ^ 2) (pow_ne_zero 2 h), -((g.c / p : ℤ) : ZMod p) * g.d⟩
      else AGL1.one p
    have hΦ : ∀ (g : SL2Z) (c' : ℤ), InGamma0 p g → g.c = p * c' →
        ((Φ g).scale : ZMod p) = (g.d : ZMod p) ^ 2 ∧ (Φ g).shift = -(c' : ZMod p) * g.d := by
      intro g c' hg hc
      have hd0 : (g.d : ZMod p) ≠ 0 := fun h0 => by
        have := (hdet p g hg).1
        rw [h0, mul_zero] at this
        exact zero_ne_one this
      have hcp : g.c / p = c' := by rw [hc, Int.mul_ediv_cancel_left _ hp0]
      rw [show Φ g = ⟨Units.mk0 _ (pow_ne_zero 2 hd0), -((g.c / p : ℤ) : ZMod p) * g.d⟩ from
        dif_pos hd0, hcp]
      exact ⟨Units.val_mk0 (pow_ne_zero 2 hd0), rfl⟩
    refine ⟨Φ, ?_, ?_, ?_, ?_⟩
    · obtain ⟨hs, ht⟩ := hΦ SL2Z.one 0 (dvd_zero _) (by simp [SL2Z.one])
      apply extA
      · apply Units.ext
        rw [hs]
        simp [SL2Z.one, AGL1.one]
      · rw [ht]
        simp [AGL1.one]
    · intro g₁ g₂ hg₁ hg₂
      obtain ⟨c1, hc1⟩ := id hg₁
      obtain ⟨c2, hc2⟩ := id hg₂
      have hpc : (SL2Z.mul g₁ g₂).c = p * (c1 * g₂.a + g₁.d * c2) := by
        simp only [SL2Z.mul]
        rw [hc1, hc2]
        ring
      obtain ⟨hs, ht⟩ := hΦ _ _ ⟨_, hpc⟩ hpc
      obtain ⟨hs1, ht1⟩ := hΦ g₁ c1 hg₁ hc1
      obtain ⟨hs2, ht2⟩ := hΦ g₂ c2 hg₂ hc2
      obtain ⟨-, hz1⟩ := hdet p g₁ hg₁
      obtain ⟨ha2, -⟩ := hdet p g₂ hg₂
      apply extA
      · apply Units.ext
        rw [hs]
        simp only [AGL1.mul, Units.val_mul]
        rw [hs1, hs2]
        simp only [SL2Z.mul]
        push_cast
        linear_combination ((g₂.b : ZMod p) * ((g₁.c : ZMod p) * g₂.b + 2 * g₁.d * g₂.d)) * hz1
      · rw [ht]
        simp only [AGL1.mul]
        rw [hs1, ht1, ht2]
        simp only [SL2Z.mul]
        push_cast
        linear_combination (-((c1 : ZMod p) * g₂.a + (g₁.d : ZMod p) * c2) * g₂.b) * hz1
          - (c1 : ZMod p) * g₁.d * ha2
    · intro g hg x
      obtain ⟨c', hc'⟩ := id hg
      obtain ⟨hs, ht⟩ := hΦ g c' hg hc'
      obtain ⟨had, -⟩ := hdet p g hg
      apply (keyc p hp _ ((((AGL1.act (Φ g) x).val : ℕ) : ℤ) * g.a
        - (((AGL1.act (Φ g) x).val : ℕ) : ℤ) * g.b * p * ((x.val : ℕ) : ℤ) + c'
        - g.d * ((x.val : ℕ) : ℤ)) (by simp only [SL2Z.mul, SL2Z.inv, leftCosetRep]; rw [hc']; ring)).mpr
      push_cast
      simp only [ZMod.natCast_zmod_val, ZMod.natCast_self, AGL1.act]
      rw [hs, ht]
      linear_combination ((g.d : ZMod p) * x - c') * had
    · intro g hg
      obtain ⟨c', hc'⟩ := id hg
      obtain ⟨hs, ht⟩ := hΦ g c' hg hc'
      obtain ⟨had, -⟩ := hdet p g hg
      have hd0 : (g.d : ZMod p) ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at had
        exact zero_ne_one had
      constructor
      · intro h1 hh hhg
        have hd2 : (g.d : ZMod p) ^ 2 = 1 := by rw [← hs, h1]; rfl
        have hc0 : (c' : ZMod p) = 0 := by
          have h0 : -(c' : ZMod p) * g.d = 0 := by rw [← ht, h1]; rfl
          rcases mul_eq_zero.mp h0 with h | h
          · exact neg_eq_zero.mp h
          · exact absurd h hd0
        obtain ⟨e, he⟩ := id hhg
        apply (keyc p hp _ (-e * g.a * hh.a - e * e * p * g.b + hh.a * hh.a * c' + hh.a * g.d * e)
          (by simp only [SL2Z.mul, SL2Z.inv]; rw [hc', he]; ring)).mpr
        push_cast
        simp only [ZMod.natCast_self]
        linear_combination ((e : ZMod p) * hh.a * g.a) * hd2 - ((e : ZMod p) * hh.a * g.d) * had
          + (hh.a : ZMod p) ^ 2 * hc0
      · intro hall
        have h1 := hall SL2Z.one (dvd_zero _)
        have hc0 : (c' : ZMod p) = 0 := (keyc p hp _ c'
          (by simp only [SL2Z.mul, SL2Z.inv, SL2Z.one]; rw [hc']; ring)).mp h1
        have h2 := hall ⟨1, 0, p, 1, by ring⟩ (dvd_refl _)
        have hda := (keyc p hp _ (-g.a - p * g.b + c' + g.d)
          (by simp only [SL2Z.mul, SL2Z.inv]; rw [hc']; ring)).mp h2
        push_cast at hda
        simp only [ZMod.natCast_self] at hda
        apply extA
        · apply Units.ext
          rw [hs]
          show (g.d : ZMod p) ^ 2 = 1
          linear_combination (g.d : ZMod p) * hda - (g.d : ZMod p) * hc0 + had
        · rw [ht]
          show -(c' : ZMod p) * g.d = 0
          linear_combination (-(g.d : ZMod p)) * hc0
  · -- Part 3
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have hsc : ∀ g h : AGL1 p, (AGL1.comm g h).scale = 1 := by
      intro g h
      show g.scale * h.scale * (g.scale⁻¹ * h.scale⁻¹) = 1
      rw [← mul_inv_rev, mul_comm h.scale g.scale, mul_inv_cancel]
    have hcomm : ∀ u v : AGL1 p, u.scale = 1 → v.scale = 1 → AGL1.comm u v = AGL1.one p := by
      rintro ⟨us, ut⟩ ⟨vs, vt⟩ hu hv
      dsimp only at hu hv
      subst hu hv
      apply extA
      · simp [AGL1.comm, AGL1.mul, AGL1.inv, AGL1.one]
      · simp [AGL1.comm, AGL1.mul, AGL1.inv, AGL1.one]
        abel
    refine ⟨hsc, fun g₁ h₁ g₂ h₂ => hcomm _ _ (hsc _ _) (hsc _ _), ?_⟩
    let E : AGL1 p ≃ (ZMod p)ˣ × ZMod p :=
      ⟨fun g => (g.scale, g.shift), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
    have hcard : Fintype.card ((ZMod p)ˣ × ZMod p) = p * (p - 1) := by
      rw [Fintype.card_prod, ZMod.card_units, ZMod.card, mul_comm]
    exact ⟨E.trans (Fintype.equivFinOfCardEq hcard), Equiv.bijective _⟩
  · -- Part 4
    have ext5 : ∀ g h : SL2F5, g.a = h.a → g.b = h.b → g.c = h.c → g.d = h.d → g = h := by
      rintro ⟨a, b, c, d, _⟩ ⟨a', b', c', d', _⟩ h1 h2 h3 h4
      rw [SL2F5.mk.injEq]
      exact ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨4, 0, 0, 4, by decide⟩, fun h => absurd (congrArg SL2F5.a h) (by decide)⟩, ?_⟩
    intro H hcomm hmul
    have hD : (2 : ZMod 5) * 3 - 0 * 0 = 1 := by decide
    have hE : ∀ t : ZMod 5, H ⟨1, t, 0, 1, by ring⟩ := by
      intro t
      have : (⟨1, t, 0, 1, by ring⟩ : SL2F5) =
          SL2F5.comm ⟨2, 0, 0, 3, hD⟩ ⟨1, 2 * t, 0, 1, by ring⟩ := by
        apply ext5 <;> simp only [SL2F5.comm, SL2F5.mul, SL2F5.inv] <;> revert t <;> decide
      rw [this]
      exact hcomm _ _
    have hF : ∀ t : ZMod 5, H ⟨1, 0, t, 1, by ring⟩ := by
      intro t
      have : (⟨1, 0, t, 1, by ring⟩ : SL2F5) =
          SL2F5.comm ⟨2, 0, 0, 3, hD⟩ ⟨1, 0, 2 * t, 1, by ring⟩ := by
        apply ext5 <;> simp only [SL2F5.comm, SL2F5.mul, SL2F5.inv] <;> revert t <;> decide
      rw [this]
      exact hcomm _ _
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hne : ∀ g : SL2F5, g.c ≠ 0 → H g := by
      intro g hc
      have hgi : g.c * g.c⁻¹ = 1 := mul_inv_cancel₀ hc
      have : g = SL2F5.mul (SL2F5.mul ⟨1, (g.a - 1) * g.c⁻¹, 0, 1, by ring⟩ ⟨1, 0, g.c, 1, by ring⟩)
          ⟨1, (g.d - 1) * g.c⁻¹, 0, 1, by ring⟩ := by
        apply ext5 <;> simp only [SL2F5.mul]
        · linear_combination (1 - g.a) * hgi
        · linear_combination (-g.b - (g.a - 1) * (g.d - 1) * g.c⁻¹) * hgi + (-g.c⁻¹) * g.det_eq
        · ring
        · linear_combination (1 - g.d) * hgi
      rw [this]
      exact hmul _ _ (hmul _ _ (hE _) (hF _)) (hE _)
    intro g
    by_cases hc : g.c = 0
    · have ha : g.a ≠ 0 := by
        intro ha
        have := g.det_eq
        rw [ha, hc] at this
        simp at this
      have hg' : H (SL2F5.mul ⟨1, 0, -1, 1, by ring⟩ g) := hne _ (by
        simp only [SL2F5.mul]
        rw [hc]
        simpa using ha)
      have : g = SL2F5.mul ⟨1, 0, 1, 1, by ring⟩ (SL2F5.mul ⟨1, 0, -1, 1, by ring⟩ g) := by
        apply ext5 <;> simp only [SL2F5.mul] <;> ring
      rw [this]
      exact hmul _ _ (hF 1) hg'
    · exact hne g hc
  · -- Part 5
    intro p hp
    constructor
    · intro h
      have h25 : p < 25 := by
        unfold genusX0Prime at h
        split_ifs at h <;> omega
      unfold genusX0Prime at h
      interval_cases p <;> revert hp h <;> norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide
