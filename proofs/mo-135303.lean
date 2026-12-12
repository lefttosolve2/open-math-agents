import OMAStatements.S_mo_135303
import Mathlib

namespace OMA.MO135303

open OMA.S_mo_135303

open OMA.S_mo_135303

theorem addfn_zero {R : Type*} [Ring R] (f : R → R) (hf : ∀ x y, f (x + y) = f x + f y) :
    f 0 = 0 := by
  have h : f 0 + f 0 = f 0 + 0 := by
    rw [← hf, add_zero, add_zero]
  exact add_left_cancel h

theorem addfn_neg {R : Type*} [Ring R] (f : R → R) (hf : ∀ x y, f (x + y) = f x + f y) (x : R) :
    f (-x) = -f x := by
  have h : f x + f (-x) = 0 := by
    rw [← hf, add_neg_cancel, addfn_zero f hf]
  exact eq_neg_of_add_eq_zero_right h

theorem addfn_sub {R : Type*} [Ring R] (f : R → R) (hf : ∀ x y, f (x + y) = f x + f y) (x y : R) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg x y, hf, addfn_neg f hf, ← sub_eq_add_neg]

theorem addfn_two {R : Type*} [Ring R] (f : R → R) (hf : ∀ x y, f (x + y) = f x + f y) (x : R) :
    f (2 * x) = 2 * f x := by
  rw [two_mul x, hf, ← two_mul]

theorem sc11 {R : Type*} [Ring R] (x y : R) : superComm 1 1 x y = x * y + y * x := by
  simp [superComm]

theorem sc33 {R : Type*} [Ring R] (x y : R) : superComm 3 3 x y = x * y + y * x := by
  simp [superComm]

theorem sc35 {R : Type*} [Ring R] (x y : R) : superComm 3 5 x y = x * y + y * x := by
  simp [superComm]

theorem sc12 {R : Type*} [Ring R] (x y : R) : superComm 1 2 x y = x * y - y * x := by
  simp [superComm]

theorem sc21 {R : Type*} [Ring R] (x y : R) : superComm 2 1 x y = x * y - y * x := by
  simp [superComm]

theorem mcDef {R : Type*} [Ring R] (a b : R) : masseyCube a b = a * b + b * a := by
  unfold masseyCube
  exact sc35 a b

theorem mtDef {R : Type*} [Ring R] (σ : R → R) (x z u v : R) :
    masseyTriple σ x z u v = σ x * v - u * z := rfl

theorem partA4 {R : Type*} [Ring R] (d σ : R → R)
    (hadd : ∀ x y, d (x + y) = d x + d y)
    (hσadd : ∀ x y, σ (x + y) = σ x + σ y)
    (hσmul : ∀ x y, σ (x * y) = σ x * σ y)
    (hdσ : ∀ x, d (σ x) = -σ (d x))
    (hdd : ∀ x, d (d x) = 0)
    (hl : ∀ x y, d (x * y) = d x * y + σ x * d y)
    (a b : R) (ha : σ a = -a) (hda : d a = 0) (hb : σ b = -b) (hdb : d b = a * a + a * a)
    (w : R) (hw : σ w = w) :
    σ (a + d w) = -(a + d w) ∧ d (a + d w) = 0 ∧
    σ (b + 2 * (w * a - a * w + w * d w)) = -(b + 2 * (w * a - a * w + w * d w)) ∧
    d (b + 2 * (w * a - a * w + w * d w)) = superComm 3 3 (a + d w) (a + d w) ∧
    masseyCube (a + d w) (b + 2 * (w * a - a * w + w * d w)) - masseyCube a b =
      d (w * b - b * w + 2 * (w * w * a - w * a * w + w * w * d w)) := by
  have hse : σ (d w) = -d w := by
    have t := hdσ w
    rw [hw] at t
    exact (neg_eq_iff_eq_neg.mpr t).symm
  have hσ2 : ∀ x, σ (2 * x) = 2 * σ x := addfn_two σ hσadd
  have hd2 : ∀ x, d (2 * x) = 2 * d x := addfn_two d hadd
  have hσs : ∀ x y, σ (x - y) = σ x - σ y := addfn_sub σ hσadd
  have hds : ∀ x y, d (x - y) = d x - d y := addfn_sub d hadd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hσadd, ha, hse]
    abel
  · rw [hadd, hda, hdd, add_zero]
  · rw [hσadd, hσ2, hσadd, hσs]
    simp only [hσmul, hb, hw, ha, hse]
    noncomm_ring
  · rw [sc33, hadd, hd2, hadd, hds]
    simp only [hl, hdb, hda, hdd, hw, ha]
    noncomm_ring
  · rw [mcDef, mcDef, hadd, hds, hd2, hadd, hds]
    simp only [hl, hσmul, hdb, hda, hdd, hw, ha, hb]
    noncomm_ring

theorem partA {R : Type*} [Ring R] (d σ : R → R) (h : IsParityDGA d σ) (a b : R)
    (ha : σ a = -a) (hda : d a = 0) (hb : σ b = -b) (hdb : d b = superComm 3 3 a a) :
    d (masseyCube a b) = 0 ∧
    masseyCube a b = -masseyTriple σ a a b b ∧
    (∀ b' : R, d b' = superComm 3 3 a a →
      masseyCube a b' - masseyCube a b = superComm 3 5 a (b' - b) ∧
      d (b' - b) = 0) ∧
    (∀ w : R, σ w = w →
      let a' := a + d w
      let b' := b + 2 * (w * a - a * w + w * d w)
      σ a' = -a' ∧ d a' = 0 ∧ σ b' = -b' ∧ d b' = superComm 3 3 a' a' ∧
      masseyCube a' b' - masseyCube a b =
        d (w * b - b * w + 2 * (w * w * a - w * a * w + w * w * d w))) := by
  obtain ⟨hadd, _, hσadd, hσmul, _, hdσ, hdd, hl⟩ := h
  rw [sc33] at hdb
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mcDef, hadd, hl, hl, hda, hdb, ha, hb]
    noncomm_ring
  · rw [mcDef, mtDef, ha]
    noncomm_ring
  · intro b' hdb'
    rw [sc33] at hdb'
    constructor
    · rw [mcDef, mcDef, sc35]
      noncomm_ring
    · rw [addfn_sub d hadd, hdb', hdb, sub_self]
  · intro w hw
    exact partA4 d σ hadd hσadd hσmul hdσ hdd hl a b ha hda hb hdb w hw

theorem partB {R : Type*} [Ring R] (d σ : R → R) (h : IsParityDGA d σ) (x y z u v : R)
    (hx : d x = 0) (hy : d y = 0) (hz : d z = 0) (hu : d u = x * y) (hv : d v = y * z) :
    d (masseyTriple σ x z u v) = 0 ∧
    (∀ u' v' : R, d u' = x * y → d v' = y * z →
      masseyTriple σ x z u' v' - masseyTriple σ x z u v =
        σ x * (v' - v) - (u' - u) * z ∧
      d (u' - u) = 0 ∧ d (v' - v) = 0) ∧
    (∀ w : R,
      d (u + w * y) = (x + d w) * y ∧
      masseyTriple σ (x + d w) z (u + w * y) v - masseyTriple σ x z u v =
        -d (σ w * v)) ∧
    (σ u = -(σ x * σ y) → ∀ w : R,
      d (v + σ y * w) = y * (z + d w) ∧
      masseyTriple σ x (z + d w) u (v + σ y * w) - masseyTriple σ x z u v =
        -d (σ u * w)) := by
  obtain ⟨hadd, _, hσadd, hσmul, hσσ, hdσ, _, hl⟩ := h
  have hσ0 : σ 0 = 0 := addfn_zero σ hσadd
  have hds : ∀ p q, d (p - q) = d p - d q := addfn_sub d hadd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mtDef, hds, hl, hl, hdσ, hσσ, hx, hz, hu, hv, hσ0]
    noncomm_ring
  · intro u' v' hu' hv'
    refine ⟨?_, ?_, ?_⟩
    · rw [mtDef, mtDef]
      noncomm_ring
    · rw [hds, hu', hu, sub_self]
    · rw [hds, hv', hv, sub_self]
  · intro w
    constructor
    · rw [hadd, hl, hu, hy]
      noncomm_ring
    · rw [mtDef, mtDef, hσadd, hl, hdσ, hσσ, hv]
      noncomm_ring
  · intro _ w
    constructor
    · rw [hadd, hl, hdσ, hσσ, hv, hy, hσ0]
      noncomm_ring
    · rw [mtDef, mtDef, hl, hdσ, hσσ, hu, hσmul]
      noncomm_ring

theorem partC1 {R : Type*} [Ring R] (x y z : R) :
    superComm 1 2 x (superComm 1 1 y z) +
    superComm 1 2 y (superComm 1 1 z x) +
    superComm 1 2 z (superComm 1 1 x y) = 0 := by
  rw [sc12, sc12, sc12, sc11, sc11, sc11]
  noncomm_ring

theorem partC2 {R : Type*} [Ring R] (d σ : R → R) (h : IsParityDGA d σ) (x y : R)
    (hx : σ x = -x) (hy : σ y = -y) :
    d (superComm 1 1 x y) = superComm 2 1 (d x) y - superComm 1 2 x (d y) := by
  obtain ⟨hadd, _, _, _, _, _, _, hl⟩ := h
  rw [sc11, sc21, sc12, hadd, hl, hl, hx, hy]
  noncomm_ring

theorem partD1 {R : Type*} [CommRing R] (d₃ : R → R) (h : IsDerivation d₃) (t u : R)
    (ht : d₃ t = u) (k : ℕ) :
    d₃ (t ^ (k + 1)) = ((k + 1 : ℕ) : R) * t ^ k * u := by
  obtain ⟨_, hmul⟩ := h
  induction k with
  | zero =>
    simp [ht]
  | succ k ih =>
    rw [pow_succ t (k + 1), hmul, ih, ht]
    push_cast
    ring

theorem partD2 {R : Type*} [CommRing R] (d₃ : R → R) (h : IsDerivation d₃) (t u : R)
    (ht : d₃ t = u) {M : Type*} [AddCommGroup M] (d₅ : R →+ M)
    (h5 : ∀ x, d₅ (d₃ x) = 0) (k : ℕ) :
    (k + 1) • d₅ (t ^ k * u) = 0 := by
  have e := h5 (t ^ (k + 1))
  rw [partD1 d₃ h t u ht k, mul_assoc, ← nsmul_eq_mul, map_nsmul] at e
  exact e

theorem main' : 
    (∀ {R : Type*} [Ring R] (d σ : R → R), IsParityDGA d σ →
      ∀ a b : R, σ a = -a → d a = 0 → σ b = -b → d b = superComm 3 3 a a →
        d (masseyCube a b) = 0 ∧
        masseyCube a b = -masseyTriple σ a a b b ∧
        (∀ b' : R, d b' = superComm 3 3 a a →
          masseyCube a b' - masseyCube a b = superComm 3 5 a (b' - b) ∧
          d (b' - b) = 0) ∧
        (∀ w : R, σ w = w →
          let a' := a + d w
          let b' := b + 2 * (w * a - a * w + w * d w)
          σ a' = -a' ∧ d a' = 0 ∧ σ b' = -b' ∧ d b' = superComm 3 3 a' a' ∧
          masseyCube a' b' - masseyCube a b =
            d (w * b - b * w + 2 * (w * w * a - w * a * w + w * w * d w)))) ∧
    (∀ {R : Type*} [Ring R] (d σ : R → R), IsParityDGA d σ →
      ∀ x y z u v : R, d x = 0 → d y = 0 → d z = 0 →
        d u = x * y → d v = y * z →
        d (masseyTriple σ x z u v) = 0 ∧
        (∀ u' v' : R, d u' = x * y → d v' = y * z →
          masseyTriple σ x z u' v' - masseyTriple σ x z u v =
            σ x * (v' - v) - (u' - u) * z ∧
          d (u' - u) = 0 ∧ d (v' - v) = 0) ∧
        (∀ w : R,
          d (u + w * y) = (x + d w) * y ∧
          masseyTriple σ (x + d w) z (u + w * y) v - masseyTriple σ x z u v =
            -d (σ w * v)) ∧
        (σ u = -(σ x * σ y) → ∀ w : R,
          d (v + σ y * w) = y * (z + d w) ∧
          masseyTriple σ x (z + d w) u (v + σ y * w) - masseyTriple σ x z u v =
            -d (σ u * w))) ∧
    (∀ {R : Type*} [Ring R],
      (∀ x y z : R,
        superComm 1 2 x (superComm 1 1 y z) +
        superComm 1 2 y (superComm 1 1 z x) +
        superComm 1 2 z (superComm 1 1 x y) = 0) ∧
      (∀ (d σ : R → R), IsParityDGA d σ →
        ∀ x y : R, σ x = -x → σ y = -y →
          d (superComm 1 1 x y) = superComm 2 1 (d x) y - superComm 1 2 x (d y))) ∧
    (∀ {R : Type*} [CommRing R] (d₃ : R → R), IsDerivation d₃ →
      ∀ t u : R, d₃ t = u →
        (∀ k : ℕ, d₃ (t ^ (k + 1)) = ((k + 1 : ℕ) : R) * t ^ k * u) ∧
        (∀ {M : Type*} [AddCommGroup M] (d₅ : R →+ M),
          (∀ x, d₅ (d₃ x) = 0) →
          ∀ k : ℕ, (k + 1) • d₅ (t ^ k * u) = 0))
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ d σ h a b ha hda hb hdb
    exact partA d σ h a b ha hda hb hdb
  · intro R _ d σ h x y z u v hx hy hz hu hv
    exact partB d σ h x y z u v hx hy hz hu hv
  · intro R _
    exact ⟨partC1, partC2⟩
  · intro R _ d₃ h t u ht
    refine ⟨partD1 d₃ h t u ht, ?_⟩
    intro M _ d₅ h5 k
    exact partD2 d₃ h t u ht d₅ h5 k

end OMA.MO135303

theorem OMA.solution : type_of% @OMA.S_mo_135303.main := by
  exact OMA.MO135303.main'
