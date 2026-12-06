import OMAStatements.S_mo_429289
import Mathlib

namespace OMA.P429289
open scoped Matrix

variable {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mv (b : Module.Basis ι ℤ S) (x y : S) :
    Algebra.leftMulMatrix b x *ᵥ ⇑(b.repr y) = ⇑(b.repr (x * y)) :=
  Algebra.leftMulMatrix_mulVec_repr b x y

lemma repr_symm (b : Module.Basis ι ℤ S) (v : ι → ℤ) : ⇑(b.repr (b.equivFun.symm v)) = v := by
  have := b.equivFun.apply_symm_apply v
  exact this

lemma eq_of_repr (b : Module.Basis ι ℤ S) (x y : S) (h : ⇑(b.repr x) = ⇑(b.repr y)) : x = y :=
  b.repr.injective (DFunLike.coe_injective h)

lemma det_ne_zero [IsDomain S] (b : Module.Basis ι ℤ S) (p : S) (hp : p ≠ 0) :
    (Algebra.leftMulMatrix b p).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hPv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv
  have h1 := mv b p (b.equivFun.symm v)
  rw [repr_symm, hPv] at h1
  have h2 : p * b.equivFun.symm v = 0 := by
    apply eq_of_repr b
    rw [← h1, map_zero]; rfl
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hp
  · rw [← repr_symm b v, h3, map_zero]; rfl

lemma unit_of_det (b : Module.Basis ι ℤ S) (r : S) (hR : (Algebra.leftMulMatrix b r).det.natAbs = 1) :
    IsUnit r := by
  set R := Algebra.leftMulMatrix b r with hRdef
  have hdd : R.det * R.det = 1 := by
    rcases Int.natAbs_eq R.det with h | h <;> rw [h, hR] <;> norm_num
  let v : ι → ℤ := R.det • (R.adjugate *ᵥ ⇑(b.repr 1))
  have hv : R *ᵥ v = ⇑(b.repr 1) := by
    simp only [v, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, hdd, one_smul]
  have h : r * b.equivFun.symm v = 1 := by
    apply eq_of_repr b
    rw [← mv, repr_symm, hv]
  exact ⟨⟨r, b.equivFun.symm v, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem gen [IsDomain S] (b : Module.Basis ι ℤ S) (p q : S) (hp : p ≠ 0) :
    Associated p q ↔
      (∀ i, (Algebra.leftMulMatrix b p).det ∣
          ((Algebra.leftMulMatrix b p).adjugate *ᵥ ⇑(b.repr q)) i) ∧
        (Algebra.leftMulMatrix b q).det.natAbs = (Algebra.leftMulMatrix b p).det.natAbs := by
  set P := Algebra.leftMulMatrix b p with hP
  have hD := det_ne_zero b p hp
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · rw [← mv, ← hP, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      exact ⟨_, rfl⟩
    · rw [map_mul, Matrix.det_mul, Int.natAbs_mul]
      have hu : (Algebra.leftMulMatrix b (u : S)).det * (Algebra.leftMulMatrix b ((u⁻¹ : Sˣ) : S)).det = 1 := by
        rw [← Matrix.det_mul, ← map_mul, Units.mul_inv, map_one, Matrix.det_one]
      have : (Algebra.leftMulMatrix b (u : S)).det.natAbs = 1 := by
        have h2 := congrArg Int.natAbs hu
        rw [Int.natAbs_mul, Int.natAbs_one] at h2
        exact Nat.eq_one_of_mul_eq_one_right h2
      rw [this, mul_one]
  · rintro ⟨hdiv, hnorm⟩
    let rv : ι → ℤ := fun i => (P.adjugate *ᵥ ⇑(b.repr q)) i / P.det
    have hrv : P.det • rv = P.adjugate *ᵥ ⇑(b.repr q) := by
      funext i
      simp only [rv, Pi.smul_apply, smul_eq_mul]
      exact Int.mul_ediv_cancel' (hdiv i)
    have hPr : P *ᵥ rv = ⇑(b.repr q) := by
      have h1 : P *ᵥ (P.det • rv) = P.det • ⇑(b.repr q) := by
        rw [hrv, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [Matrix.mulVec_smul] at h1
      funext i
      have := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact mul_left_cancel₀ hD this
    set r := b.equivFun.symm rv with hr
    have hq : p * r = q := by
      apply eq_of_repr b
      rw [← mv, repr_symm, hPr]
    have hR : (Algebra.leftMulMatrix b r).det.natAbs = 1 := by
      rw [← hq, map_mul, Matrix.det_mul, Int.natAbs_mul, ← hP] at hnorm
      have hD' : P.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
      have := hnorm
      nth_rewrite 2 [← mul_one P.det.natAbs] at this
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hD') this
    obtain ⟨w, hw⟩ := unit_of_det b r hR
    exact ⟨w, by rw [hw, hq]⟩

end OMA.P429289

open Polynomial OMA.S_mo_429289 in
theorem OMA.solution : type_of% @OMA.S_mo_429289.main := by
  intro n hn p q hp
  have : IsDomain (AdjoinRoot (cyclotomic n ℤ)) :=
    AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible hn).prime
  exact OMA.P429289.gen _ p q hp
