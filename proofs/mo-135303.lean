import OMAStatements.S_mo_135303
import Mathlib

open OMA.S_mo_135303

namespace OMA.P_mo_135303

variable {R : Type*} [Ring R]

lemma d_sub {d σ : R → R} (h : IsParityDGA d σ) (x y : R) :
    d (x - y) = d x - d y :=
  (AddMonoidHom.mk' d h.1).map_sub x y

lemma comm_33 (a b : R) : superComm 3 3 a b = a * b + b * a := rfl
lemma comm_11 (a b : R) : superComm 1 1 a b = a * b + b * a := rfl
lemma comm_12 (a b : R) : superComm 1 2 a b = a * b - b * a := rfl
lemma comm_21 (a b : R) : superComm 2 1 a b = a * b - b * a := rfl
lemma cube (a b : R) : masseyCube a b = a * b + b * a := rfl
lemma comm_35 (a b : R) : superComm 3 5 a b = a * b + b * a := rfl

lemma cube_part (d σ : R → R) (h : IsParityDGA d σ) (a b : R)
    (sa : σ a = -a) (da : d a = 0) (sb : σ b = -b)
    (db : d b = superComm 3 3 a a) :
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
  have ds := d_sub h
  rcases h with ⟨dadd, sone, sadd, smul, sinv, dsigma, dd, dmul⟩
  have ss (x y : R) : σ (x - y) = σ x - σ y :=
    (AddMonoidHom.mk' σ sadd).map_sub x y
  have d_one : d 1 = 0 := by
    have he : d 1 = d 1 + d 1 := by simpa only [one_mul, mul_one, sone] using dmul 1 1
    calc
      d 1 = (d 1 + d 1) - d 1 := by noncomm_ring
      _ = 0 := by rw [← he, sub_self]
  have d_two : d (2 : R) = 0 := by rw [← one_add_one_eq_two, dadd, d_one, add_zero]
  have s_two : σ (2 : R) = 2 := by rw [← one_add_one_eq_two, sadd, sone]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [cube, dadd, dmul, da, sa, sb, db, comm_33]
    noncomm_ring
  · rw [cube, masseyTriple, sa]
    noncomm_ring
  · intro b' db'
    constructor
    · simp only [cube, comm_35]
      noncomm_ring
    · rw [ds, db', db, sub_self]
  · intro w sw
    dsimp only
    have sd : σ (d w) = -d w := by
      have he := dsigma w
      rw [sw] at he
      rw [← neg_neg (σ (d w)), ← he]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sadd, sa, sd, neg_add]
    · rw [dadd, da, dd, add_zero]
    · simp only [sadd, ss, smul, s_two, sa, sb, sw, sd]
      noncomm_ring
    · simp only [dadd, ds, dmul, d_two, s_two, db, comm_33, da, dd, sa, sw]
      noncomm_ring
    · simp only [cube, dadd, ds, dmul, d_two, s_two, db, comm_33, da, dd, smul, sa, sb, sw]
      noncomm_ring

end OMA.P_mo_135303

open OMA.P_mo_135303

theorem OMA.solution : type_of% @OMA.S_mo_135303.main := by
  refine ⟨cube_part, ?_, ?_, ?_⟩
  · intro R _ d σ h x y z u v dx dy dz du dv
    have ds := d_sub h
    rcases h with ⟨dadd, sone, sadd, smul, sinv, dsigma, dd, dmul⟩
    have szero : σ 0 = 0 := (AddMonoidHom.mk' σ sadd).map_zero
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [masseyTriple, ds, dmul, dsigma, sinv, dx, dz, szero, du, dv]
      noncomm_ring
    · intro u' v' du' dv'
      refine ⟨?_, by rw [ds, du', du, sub_self], by rw [ds, dv', dv, sub_self]⟩
      simp only [masseyTriple]
      noncomm_ring
    · intro w
      constructor
      · simp only [dadd, dmul, du, dy]
        noncomm_ring
      · simp only [masseyTriple, sadd, dmul, dsigma, sinv, dv]
        noncomm_ring
    · intro su w
      constructor
      · simp only [dadd, dmul, dsigma, sinv, dy, szero, dv]
        noncomm_ring
      · simp only [masseyTriple, dmul, dsigma, du, smul, sinv]
        noncomm_ring
  · intro R _
    constructor
    · intro x y z
      simp only [comm_11, comm_12]
      noncomm_ring
    · intro d σ h x y sx sy
      simp only [comm_11, comm_12, comm_21, h.1, h.2.2.2.2.2.2.2, sx, sy]
      noncomm_ring
  · intro R _ d h t u ht
    have hp : ∀ k : ℕ, d (t ^ (k + 1)) = ((k + 1 : ℕ) : R) * t ^ k * u := by
      intro k
      induction k with
      | zero => simpa using ht
      | succ k ih =>
        rw [pow_succ' t (k + 1), h.2, ht, ih, Nat.cast_succ, pow_succ t k]
        push_cast
        ring
    refine ⟨hp, ?_⟩
    intro M _ f hf k
    have hk := hf (t ^ (k + 1))
    rw [hp, mul_assoc, ← nsmul_eq_mul, map_nsmul] at hk
    exact hk
