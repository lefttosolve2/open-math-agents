import OMAStatements.S_mo_155087
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

-- For each p : ℕ and k : SL2Z, cosetCoord p k is
-- -((k.c / (p : ℤ) : ℤ) : ZMod p) * (k.d : ZMod p).
-- Crux: for every p : ℕ with p ≠ 0 and every g h : SL2Z,
-- InGamma0 p g → InGamma0 p h →
-- cosetCoord p (SL2Z.mul g h) = (g.d : ZMod p)^2 * cosetCoord p h + cosetCoord p g.

open OMA.S_mo_155087

private def lowerQuot (p : ℕ) (g : SL2Z) : ℤ :=
  g.c / (p : ℤ)

private def cosetCoord (p : ℕ) (g : SL2Z) : ZMod p :=
  -(lowerQuot p g : ZMod p) * (g.d : ZMod p)

private theorem lowerFactor {p : ℕ} {g : SL2Z} (hg : InGamma0 p g) :
    g.c = (p : ℤ) * lowerQuot p g :=
  (Int.mul_ediv_cancel' hg).symm

private theorem castLowerZero {p : ℕ} {g : SL2Z} (hg : InGamma0 p g) :
    (g.c : ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd g.c p).2 hg

private theorem castDiagonal {p : ℕ} {g : SL2Z} (hg : InGamma0 p g) :
    (g.a : ZMod p) * (g.d : ZMod p) = 1 := by
  have h := congrArg (fun z : ℤ => (z : ZMod p)) g.det_eq
  simpa [castLowerZero hg] using h

private theorem castDNonzero {p : ℕ} [Fact p.Prime] {g : SL2Z} (hg : InGamma0 p g) :
    (g.d : ZMod p) ≠ 0 :=
  right_ne_zero_of_mul (by rw [castDiagonal hg]; exact one_ne_zero)

private theorem gammaMul {p : ℕ} {g h : SL2Z}
    (hg : InGamma0 p g) (hh : InGamma0 p h) : InGamma0 p (SL2Z.mul g h) :=
  dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_right hh _)

private theorem lowerQuotMul {p : ℕ} [NeZero p] {g h : SL2Z}
    (hg : InGamma0 p g) (hh : InGamma0 p h) :
    lowerQuot p (SL2Z.mul g h) = lowerQuot p g * h.a + g.d * lowerQuot p h := by
  have he : (SL2Z.mul g h).c =
      (p : ℤ) * (lowerQuot p g * h.a + g.d * lowerQuot p h) := by
    change g.c * h.a + g.d * h.c = _
    rw [lowerFactor hg, lowerFactor hh]
    ring
  change (SL2Z.mul g h).c / (p : ℤ) = _
  rw [he, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr (NeZero.ne p))]

private theorem castDMul {p : ℕ} {g h : SL2Z} (hg : InGamma0 p g) :
    ((SL2Z.mul g h).d : ZMod p) = (g.d : ZMod p) * (h.d : ZMod p) := by
  change ((g.c * h.b + g.d * h.d : ℤ) : ZMod p) = _
  simp [castLowerZero hg]

private theorem cosetCoordMul {p : ℕ} [NeZero p] {g h : SL2Z}
    (hg : InGamma0 p g) (hh : InGamma0 p h) :
    cosetCoord p (SL2Z.mul g h) = (g.d : ZMod p)^2 * cosetCoord p h + cosetCoord p g := by
  simp only [cosetCoord, lowerQuotMul hg hh, castDMul hg, Int.cast_add, Int.cast_mul]
  linear_combination -((lowerQuot p g : ZMod p) * (g.d : ZMod p)) * castDiagonal hh

private theorem cosetCriterion {p : ℕ} [Fact p.Prime] {h k : SL2Z}
    (hh : InGamma0 p h) (hk : InGamma0 p k) :
    InGamma0 (p * p) (SL2Z.mul (SL2Z.inv h) k) ↔ cosetCoord p h = cosetCoord p k := by
  have hf : (SL2Z.mul (SL2Z.inv h) k).c =
      (p : ℤ) * (-lowerQuot p h * k.a + h.a * lowerQuot p k) := by
    change -h.c * k.a + h.a * k.c = _
    rw [lowerFactor hh, lowerFactor hk]
    ring
  unfold InGamma0
  rw [hf, Nat.cast_mul, mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hm :
      (-(lowerQuot p h : ZMod p) * (k.a : ZMod p) + (h.a : ZMod p) * (lowerQuot p k : ZMod p)) *
          ((h.d : ZMod p) * (k.d : ZMod p)) =
        cosetCoord p h - cosetCoord p k := by
    unfold cosetCoord
    linear_combination -((lowerQuot p h : ZMod p) * (h.d : ZMod p)) * castDiagonal hk +
      ((lowerQuot p k : ZMod p) * (k.d : ZMod p)) * castDiagonal hh
  rw [← (sub_eq_zero : cosetCoord p h - cosetCoord p k = 0 ↔ _), ← hm, mul_eq_zero,
    or_iff_left (mul_ne_zero (castDNonzero hh) (castDNonzero hk))]

private theorem gammaRep {p : ℕ} (x : ZMod p) : InGamma0 p (leftCosetRep p x) :=
  ⟨-(x.val : ℤ), by simp [leftCosetRep, neg_mul, mul_neg]⟩

private theorem cosetCoordRep {p : ℕ} [NeZero p] (x : ZMod p) :
    cosetCoord p (leftCosetRep p x) = x := by
  have h : lowerQuot p (leftCosetRep p x) = -(x.val : ℤ) := by
    change (-(p : ℤ) * (x.val : ℤ)) / (p : ℤ) = _
    rw [neg_mul, ← mul_neg, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr (NeZero.ne p))]
  rw [cosetCoord, h]
  change -((-(x.val : ℤ) : ℤ) : ZMod p) * ((1 : ℤ) : ZMod p) = x
  simp

private theorem affineExt {p : ℕ} {g h : AGL1 p}
    (hs : g.scale = h.scale) (ht : g.shift = h.shift) : g = h := by
  cases g
  cases h
  exact AGL1.mk.injEq .. ▸ ⟨hs, ht⟩

private noncomputable def affineAction (p : ℕ) [Fact p.Prime] (g : SL2Z) : AGL1 p := by
  classical
  exact if hg : InGamma0 p g then
    ⟨Units.mk0 ((g.d : ZMod p)^2) (pow_ne_zero 2 (castDNonzero hg)), cosetCoord p g⟩
    else AGL1.one p

private theorem affineActionScale {p : ℕ} [Fact p.Prime] {g : SL2Z} (hg : InGamma0 p g) :
    ((affineAction p g).scale : ZMod p) = (g.d : ZMod p)^2 := by
  simp [affineAction, hg]

private theorem affineActionShift {p : ℕ} [Fact p.Prime] {g : SL2Z} (hg : InGamma0 p g) :
    (affineAction p g).shift = cosetCoord p g := by
  simp [affineAction, hg]

private theorem cosetCoordAct {p : ℕ} [Fact p.Prime] {g h : SL2Z}
    (hg : InGamma0 p g) (hh : InGamma0 p h) :
    cosetCoord p (SL2Z.mul g h) = AGL1.act (affineAction p g) (cosetCoord p h) := by
  rw [AGL1.act, affineActionScale hg, affineActionShift hg, cosetCoordMul hg hh]

private theorem commScale {p : ℕ} (g h : AGL1 p) : (AGL1.comm g h).scale = 1 := by
  change (g.scale * h.scale) * (g.scale⁻¹ * h.scale⁻¹) = 1
  rw [mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel, one_mul]

private theorem commTranslations {p : ℕ} {g h : AGL1 p}
    (hg : g.scale = 1) (hh : h.scale = 1) : AGL1.comm g h = AGL1.one p := by
  apply affineExt (commScale g h)
  simp [AGL1.comm, AGL1.mul, AGL1.inv, AGL1.one, hg, hh] <;> abel

private theorem affineCard (p : ℕ) (hp : Nat.Prime p) :
    ∃ e : AGL1 p ≃ Fin (p * (p - 1)), Function.Bijective e := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let coordinates : AGL1 p ≃ ZMod p × (ZMod p)ˣ :=
    { toFun := fun g => (g.shift, g.scale)
      invFun := fun x => ⟨x.2, x.1⟩
      left_inv := by intro g; cases g; rfl
      right_inv := by intro x; cases x; rfl }
  have hc : Fintype.card (ZMod p × (ZMod p)ˣ) = p * (p - 1) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  let e := coordinates.trans (Fintype.equivFinOfCardEq hc)
  exact ⟨e, e.bijective⟩

private theorem matrixExt {g h : SL2F5}
    (ha : g.a = h.a) (hb : g.b = h.b) (hc : g.c = h.c) (hd : g.d = h.d) :
    g = h := by
  cases g
  cases h
  exact SL2F5.mk.injEq .. ▸ ⟨ha, hb, hc, hd⟩

private def upper (t : ZMod 5) : SL2F5 :=
  ⟨1, t, 0, 1, by simp⟩

private def lower (t : ZMod 5) : SL2F5 :=
  ⟨1, 0, t, 1, by simp⟩

private def diagonalTwo : SL2F5 :=
  ⟨2, 0, 0, 3, by decide⟩

private theorem upperComm (t : ZMod 5) :
    SL2F5.comm diagonalTwo (upper (2 * t)) = upper t := by
  fin_cases t <;> apply matrixExt <;> decide

private theorem lowerComm (t : ZMod 5) :
    SL2F5.comm diagonalTwo (lower (2 * t)) = lower t := by
  fin_cases t <;> apply matrixExt <;> decide

private theorem commutatorsGenerate (H : SL2F5 → Prop)
    (hcomm : ∀ g h : SL2F5, H (SL2F5.comm g h))
    (hmul : ∀ g h : SL2F5, H g → H h → H (SL2F5.mul g h)) :
    ∀ g : SL2F5, H g := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hup (t : ZMod 5) : H (upper t) := upperComm t ▸ hcomm _ _
  have hlo (t : ZMod 5) : H (lower t) := lowerComm t ▸ hcomm _ _
  have hnonzero (g : SL2F5) (hc : g.c ≠ 0) : H g := by
    let u := (g.a - 1) / g.c
    let v := (g.d - 1) / g.c
    let k := SL2F5.mul (upper u) (SL2F5.mul (lower g.c) (upper v))
    have hu : u * g.c = g.a - 1 := div_mul_cancel₀ _ hc
    have hv : v * g.c = g.d - 1 := div_mul_cancel₀ _ hc
    have ka : k.a = g.a := by
      simp [k, upper, lower, SL2F5.mul, hu]
    have kc : k.c = g.c := by
      simp [k, upper, lower, SL2F5.mul]
    have kd : k.d = g.d := by
      simp [k, upper, lower, SL2F5.mul, mul_comm g.c v, hv]
    have kb : k.b = g.b := by
      apply (mul_left_inj' hc).1
      have h := k.det_eq
      rw [ka, kc, kd] at h
      linear_combination g.det_eq - h
    have hk : k = g := matrixExt ka kb kc kd
    rw [← hk]
    exact hmul _ _ (hup u) (hmul _ _ (hlo g.c) (hup v))
  intro g
  by_cases hc : g.c = 0
  · have ha : g.a ≠ 0 := by
      intro ha
      have h := g.det_eq
      simp [ha, hc] at h
    let k := SL2F5.mul (lower 1) g
    have hk : k.c ≠ 0 := by
      simpa [k, lower, SL2F5.mul, hc] using ha
    have hback : SL2F5.mul (lower (-1)) k = g := by
      apply matrixExt <;> simp [k, lower, SL2F5.mul]
    rw [← hback]
    exact hmul _ _ (hlo (-1)) (hnonzero k hk)
  · exact hnonzero g hc

private theorem matrixNontrivial : ∃ g : SL2F5, g ≠ SL2F5.one := by
  refine ⟨upper 1, ?_⟩
  intro h
  exact (by decide : (1 : ZMod 5) ≠ 0) (congrArg SL2F5.b h)

private theorem genusZero (p : ℕ) (hp : Nat.Prime p) :
    genusX0Prime p = 0 ↔ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by
  have h2 := hp.two_le
  have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  have h6 : p ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp
  have h8 : p ≠ 8 := by rintro rfl; exact (by decide : ¬ Nat.Prime 8) hp
  have h9 : p ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hp
  have h10 : p ≠ 10 := by rintro rfl; exact (by decide : ¬ Nat.Prime 10) hp
  unfold genusX0Prime
  split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_155087.main := by
  refine ⟨?_, ?_, ?_, ⟨matrixNontrivial, commutatorsGenerate⟩, genusZero⟩
  · intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    refine ⟨gammaRep, ?_⟩
    intro g hg
    refine ⟨cosetCoord p g, (cosetCriterion (gammaRep _) hg).2 (cosetCoordRep _), ?_⟩
    intro x hx
    simpa only [cosetCoordRep] using (cosetCriterion (gammaRep x) hg).1 hx
  · intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    refine ⟨affineAction p, ?_, ?_, ?_, ?_⟩
    · have hone : InGamma0 p SL2Z.one := dvd_zero _
      apply affineExt
      · apply Units.ext
        rw [affineActionScale hone]
        simp [SL2Z.one, AGL1.one]
      · rw [affineActionShift hone]
        simp [cosetCoord, lowerQuot, SL2Z.one, AGL1.one]
    · intro g h hg hh
      have hgh := gammaMul hg hh
      apply affineExt
      · apply Units.ext
        rw [affineActionScale hgh, castDMul hg]
        change _ = ((affineAction p g).scale : ZMod p) * ((affineAction p h).scale : ZMod p)
        rw [affineActionScale hg, affineActionScale hh, mul_pow]
      · change _ = ((affineAction p g).scale : ZMod p) * (affineAction p h).shift +
            (affineAction p g).shift
        rw [affineActionShift hgh, affineActionScale hg, affineActionShift hg,
          affineActionShift hh, cosetCoordMul hg hh]
    · intro g hg x
      apply (cosetCriterion (gammaRep _) (gammaMul hg (gammaRep x))).2
      rw [cosetCoordRep, cosetCoordAct hg (gammaRep x), cosetCoordRep]
    · intro g hg
      constructor
      · intro hΦ h hh
        apply (cosetCriterion hh (gammaMul hg hh)).2
        rw [cosetCoordAct hg hh, hΦ]
        simp [AGL1.act, AGL1.one]
      · intro h
        have hfix (x : ZMod p) : AGL1.act (affineAction p g) x = x := by
          have hx := (cosetCriterion (gammaRep x) (gammaMul hg (gammaRep x))).1
            (h _ (gammaRep x))
          rw [cosetCoordAct hg (gammaRep x), cosetCoordRep] at hx
          exact hx.symm
        have hshift : (affineAction p g).shift = 0 := by
          simpa [AGL1.act] using hfix 0
        apply affineExt
        · apply Units.ext
          simpa [AGL1.act, AGL1.one, hshift] using hfix 1
        · exact hshift
  · intro p hp
    refine ⟨commScale, ?_, affineCard p hp⟩
    intro g₁ h₁ g₂ h₂
    exact commTranslations (commScale g₁ h₁) (commScale g₂ h₂)
