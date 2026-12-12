import OMAStatements.S_mo_135303
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/- Crux:
  ∀ {R : Type*} [Ring R] (d σ : R → R), IsParityDGA d σ →
    ∀ a b w : R, σ a = -a → d a = 0 → σ b = -b →
      d b = superComm 3 3 a a → σ w = w →
      let a' := a + d w
      let b' := b + 2 * (w * a - a * w + w * d w)
      masseyCube a' b' - masseyCube a b =
        d (w * b - b * w + 2 * (w * w * a - w * a * w + w * w * d w))
-/

open OMA.S_mo_135303

theorem OMA.solution : type_of% @OMA.S_mo_135303.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ d σ hdga a b hσa hda hσb hdb
    obtain ⟨dAdd, _, σAdd, σMul, _, dAnti, dd, dMul⟩ := hdga
    have dSub (x y : R) : d (x - y) = d x - d y :=
      map_sub (AddMonoidHom.mk' d dAdd) x y
    have σSub (x y : R) : σ (x - y) = σ x - σ y :=
      map_sub (AddMonoidHom.mk' σ σAdd) x y
    change d b = a * a + a * a at hdb
    refine ⟨?_, ?_, ?_, ?_⟩
    · change d (a * b + b * a) = 0
      simp only [dAdd, dMul, hda, hdb, hσa, hσb]
      noncomm_ring
    · change a * b + b * a = -(σ a * b - b * a)
      rw [hσa]
      noncomm_ring
    · intro b' hb'
      change d b' = a * a + a * a at hb'
      constructor
      · change a * b' + b' * a - (a * b + b * a) =
          a * (b' - b) + (b' - b) * a
        noncomm_ring
      · rw [dSub, hb', hdb, sub_self]
    · intro w hσw
      have hσdw : σ (d w) = -d w := by
        simpa only [hσw, neg_neg] using congrArg Neg.neg (dAnti w).symm
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [σAdd, hσa, hσdw, neg_add_rev, add_comm]
      · simp only [dAdd, hda, dd, add_zero]
      · simp only [two_mul, σAdd, σSub, σMul, hσb, hσw, hσa, hσdw]
        noncomm_ring
      · change _ = (a + d w) * (a + d w) + (a + d w) * (a + d w)
        simp only [two_mul, dAdd, dSub, dMul, hdb, hda, dd, hσw, hσa]
        noncomm_ring
      · unfold masseyCube superComm
        simp only [show (3 * 5) % 2 ≠ 0 by decide, if_false, two_mul, dAdd, dSub,
          dMul, σMul, hdb, hda, dd, hσw, hσa, hσb]
        noncomm_ring
  · intro R _ d σ hdga x y z u v hdx hdy hdz hdu hdv
    obtain ⟨dAdd, _, σAdd, σMul, σInv, dAnti, _, dMul⟩ := hdga
    have dSub (a b : R) : d (a - b) = d a - d b :=
      map_sub (AddMonoidHom.mk' d dAdd) a b
    have hσzero : σ 0 = 0 := map_zero (AddMonoidHom.mk' σ σAdd)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [masseyTriple, dSub, dMul, dAnti, hdx, hσzero, neg_zero, σInv,
        hdu, hdv, hdz, zero_mul, mul_zero, zero_add, add_zero, mul_assoc, sub_self]
    · intro u' v' hdu' hdv'
      refine ⟨?_, ?_, ?_⟩
      · unfold masseyTriple
        noncomm_ring
      · rw [dSub, hdu', hdu, sub_self]
      · rw [dSub, hdv', hdv, sub_self]
    · intro w
      constructor
      · simp only [dAdd, dMul, hdu, hdy, mul_zero, add_zero, add_mul]
      · simp only [masseyTriple, σAdd, dMul, dAnti, σInv, hdv]
        noncomm_ring
    · intro _ w
      constructor
      · simp only [dAdd, dMul, dAnti, hdy, hσzero, neg_zero, σInv,
          zero_mul, zero_add, hdv, mul_add]
      · simp only [masseyTriple, dMul, dAnti, σInv, hdu, σMul]
        noncomm_ring
  · intro R _
    constructor
    · intro x y z
      change (x * (y * z + z * y) - (y * z + z * y) * x) +
        (y * (z * x + x * z) - (z * x + x * z) * y) +
        (z * (x * y + y * x) - (x * y + y * x) * z) = 0
      noncomm_ring
    · intro d σ hdga x y hσx hσy
      obtain ⟨dAdd, _, _, _, _, _, _, dMul⟩ := hdga
      change d (x * y + y * x) = (d x * y - y * d x) - (x * d y - d y * x)
      simp only [dAdd, dMul, hσx, hσy]
      noncomm_ring
  · intro R _ d₃ hd₃ t u ht
    obtain ⟨_, dMul⟩ := hd₃
    have power (k : ℕ) : d₃ (t ^ (k + 1)) = ((k + 1 : ℕ) : R) * t ^ k * u := by
      induction k with
      | zero => simpa using ht
      | succ k ih =>
        rw [pow_succ t (k + 1), dMul, ih, ht, pow_succ t k]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
    refine ⟨power, ?_⟩
    intro M _ d₅ hd₅ k
    have h := hd₅ (t ^ (k + 1))
    rwa [power k, mul_assoc, ← nsmul_eq_mul, map_nsmul] at h
