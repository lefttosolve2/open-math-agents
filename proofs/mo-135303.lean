import OMAStatements.S_mo_135303
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

open OMA.S_mo_135303

private theorem cubeStep :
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
            d (w * b - b * w + 2 * (w * w * a - w * a * w + w * w * d w)))) := by
  intro R _ d σ hd a b ha hda hb hdb
  obtain ⟨dadd, _, sadd, smul, _, ds, dd, dmul⟩ := hd
  have dsub (x y : R) : d (x - y) = d x - d y := by
    rw [eq_sub_iff_add_eq, ← dadd, sub_add_cancel]
  have ssub (x y : R) : σ (x - y) = σ x - σ y := by
    rw [eq_sub_iff_add_eq, ← sadd, sub_add_cancel]
  change d b = a * a + a * a at hdb
  have oddComm (x y : R) : superComm 3 5 x y = x * y + y * x := rfl
  have oddSquare (x : R) : superComm 3 3 x x = x * x + x * x := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [masseyCube, oddComm, dadd, dmul, hda, hdb, ha, hb]
    noncomm_ring
  · simp only [masseyCube, oddComm, masseyTriple, ha]
    noncomm_ring
  · intro b' hdb'
    constructor
    · simp only [masseyCube, oddComm]
      noncomm_ring
    · rw [dsub, hdb', oddSquare, hdb, sub_self]
  · intro w hw
    have sdw : σ (d w) = -(d w) := by
      have h := ds w
      rw [hw] at h
      exact (neg_neg _).symm.trans (congrArg Neg.neg h.symm)
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sadd, ha, sdw]
      abel
    · rw [dadd, hda, dd, add_zero]
    · simp only [two_mul, sadd, ssub, smul, hw, ha, hb, sdw]
      noncomm_ring
    · simp only [two_mul, dadd, dsub, dmul, hdb, hda, dd, hw, ha, oddSquare]
      noncomm_ring
    · simp only [masseyCube, oddComm, two_mul, dadd, dsub, dmul, smul, hw,
        ha, hb, hda, hdb, dd]
      noncomm_ring

private theorem tripleStep :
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
            -d (σ u * w))) := by
  intro R _ d σ hd x y z u v hx hy hz hu hv
  obtain ⟨da, _, sa, sm, ss, ds, _, dm⟩ := hd
  have s0 : σ 0 = 0 := by
    apply add_left_cancel (a := σ 0)
    rw [← sa, add_zero, add_zero]
  have dsub (a b : R) : d (a - b) = d a - d b := by
    rw [eq_sub_iff_add_eq, ← da, sub_add_cancel]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [masseyTriple, dsub, dm, dm, ds, hx, s0, ss, hv, hu, hz]
    noncomm_ring
  · intro u' v' hu' hv'
    refine ⟨?_, ?_, ?_⟩
    · unfold masseyTriple
      noncomm_ring
    · rw [dsub, hu', hu, sub_self]
    · rw [dsub, hv', hv, sub_self]
  · intro w
    constructor
    · rw [da, dm, hy, hu]
      noncomm_ring
    · unfold masseyTriple
      rw [sa, dm, ds, ss, hv]
      noncomm_ring
  · intro _ w
    constructor
    · rw [da, dm, ds, hy, s0, ss, hv]
      noncomm_ring
    · unfold masseyTriple
      rw [dm, ds, hu, sm, ss]
      noncomm_ring

private theorem finishStep :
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
          ∀ k : ℕ, (k + 1) • d₅ (t ^ k * u) = 0)) := by
  constructor
  · intro R inst
    constructor
    · intro x y z
      simp [superComm]
      noncomm_ring
    · intro d σ hd x y hx hy
      obtain ⟨hadd, _, _, _, _, _, _, hmul⟩ := hd
      simp [superComm, hadd, hmul, hx, hy]
      noncomm_ring
  · intro R inst d₃ hd t u hu
    have power (k : ℕ) : d₃ (t ^ (k + 1)) = ((k + 1 : ℕ) : R) * t ^ k * u := by
      induction k with
      | zero => simp [hu]
      | succ k ih =>
        rw [pow_succ t (k + 1), hd.2, ih, hu]
        simp only [Nat.cast_succ]
        ring
    refine ⟨power, ?_⟩
    intro M instM d₅ hzero k
    rw [← map_nsmul, nsmul_eq_mul, ← mul_assoc, ← power, hzero]

theorem OMA.solution : type_of% @OMA.S_mo_135303.main := by
  exact ⟨@cubeStep, @tripleStep, finishStep⟩
