import OMAStatements.S_mo_429289
open OMA.S_mo_429289
open scoped Matrix
open Polynomial
namespace OMAAux_S_mo_429289
open scoped Matrix
open Polynomial
theorem main_aux : ∀ (n : ℕ), 0 < n → ∀ (p q : CycloInt n), p ≠ 0 →
    let b := AdjoinRoot.powerBasisAux' (cyclotomic.monic n ℤ)
    let P := Algebra.leftMulMatrix b p
    let Q := Algebra.leftMulMatrix b q
    Associated p q ↔
      (∀ i, P.det ∣ (P.adjugate *ᵥ b.repr q) i) ∧ Q.det.natAbs = P.det.natAbs  := by
  intro n hn p q hp b P Q
  have hirr : Irreducible (cyclotomic n ℤ) := cyclotomic.irreducible hn
  haveI : IsDomain (AdjoinRoot (cyclotomic n ℤ)) := by
    have hpr : Prime (cyclotomic n ℤ) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    haveI : (Ideal.span {cyclotomic n ℤ}).IsPrime :=
      (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
    exact (inferInstance : IsDomain (ℤ[X] ⧸ Ideal.span {cyclotomic n ℤ}))
  have hmul : ∀ x y : AdjoinRoot (cyclotomic n ℤ),
      Algebra.leftMulMatrix b x *ᵥ (b.repr y) = b.repr (x * y) := by
    intro x y
    exact Algebra.leftMulMatrix_mulVec_repr b x y
  have hdet : ∀ x : AdjoinRoot (cyclotomic n ℤ), (Algebra.leftMulMatrix b x).det = Algebra.norm ℤ x :=
    fun x => (Algebra.norm_eq_matrix_det b x).symm
  have hP0 : P.det ≠ 0 := by
    show (Algebra.leftMulMatrix b p).det ≠ 0
    rw [hdet]
    haveI := Module.Free.of_basis b
    haveI := Module.Finite.of_basis b
    exact Algebra.norm_ne_zero_iff.mpr hp
  have hdvd : p ∣ q ↔ ∀ i, P.det ∣ (P.adjugate *ᵥ b.repr q) i := by
    constructor
    · rintro ⟨r, hr⟩ i
      have : P.adjugate *ᵥ b.repr q = P.det • (b.repr r : _ → ℤ) := by
        rw [hr, ← hmul p r]
        show P.adjugate *ᵥ (P *ᵥ b.repr r) = _
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [this]
      exact ⟨_, rfl⟩
    · intro h
      choose w hw using h
      let r := b.equivFun.symm w
      have hr : (b.repr r : _ → ℤ) = w := by
        have := b.equivFun.apply_symm_apply w
        exact this
      have h1 : P.adjugate *ᵥ b.repr q = P.det • w := by
        funext i
        rw [hw i]
        rfl
      have h2 := congrArg (fun v => P *ᵥ v) h1
      simp only [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_smul] at h2
      have h3 : (b.repr q : _ → ℤ) = P *ᵥ w := by
        funext i
        have := congrFun h2 i
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact mul_left_cancel₀ hP0 this
      refine ⟨r, ?_⟩
      apply b.equivFun.injective
      show (b.repr q : _ → ℤ) = (b.repr (p * r) : _ → ℤ)
      rw [h3, ← hmul p r, hr]
  have hQ : ∀ r, q = p * r → Q.det = P.det * (Algebra.leftMulMatrix b r).det := by
    intro r hr
    show (Algebra.leftMulMatrix b q).det = (Algebra.leftMulMatrix b p).det * _
    rw [hr, map_mul, Matrix.det_mul]
  rw [← hdvd]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨u, hu.symm⟩, ?_⟩
    rw [hQ u hu.symm, Int.natAbs_mul]
    have : IsUnit (Algebra.leftMulMatrix b (u : AdjoinRoot (cyclotomic n ℤ))).det := by
      rw [hdet]
      exact u.isUnit.map (Algebra.norm ℤ)
    rw [Int.isUnit_iff_natAbs_eq.mp this, mul_one]
  · rintro ⟨⟨r, hr⟩, h⟩
    rw [hQ r hr, Int.natAbs_mul] at h
    have h1 : (Algebra.leftMulMatrix b r).det.natAbs = 1 := by
      have h0 : P.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hP0
      exact mul_left_cancel₀ h0 (h.trans (mul_one _).symm)
    have h2 : IsUnit (Algebra.leftMulMatrix b r) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Int.isUnit_iff_natAbs_eq.mpr h1)
    obtain ⟨M, hM⟩ := h2.exists_right_inv
    have h3 : Algebra.leftMulMatrix b r *ᵥ (M *ᵥ b.repr 1) = b.repr 1 := by
      rw [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
    let s := b.equivFun.symm (M *ᵥ b.repr 1)
    have hs : (b.repr s : _ → ℤ) = M *ᵥ b.repr 1 := b.equivFun.apply_symm_apply _
    have h4 : r * s = 1 := by
      apply b.equivFun.injective
      show (b.repr (r * s) : _ → ℤ) = (b.repr 1 : _ → ℤ)
      rw [← hmul r s, hs, h3]
    exact ⟨Units.mkOfMulEqOne r s h4, hr.symm⟩
end OMAAux_S_mo_429289

theorem OMA.solution : type_of% @OMA.S_mo_429289.main := by exact @OMAAux_S_mo_429289.main_aux
