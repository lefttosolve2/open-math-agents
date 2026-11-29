import OMAStatements.S_mo_312841
import Mathlib

namespace OMA.P_mo_312841
open scoped MatrixOrder ComplexOrder

/-- Cancelling a two-sided inverse on both sides of a conjugate. -/
lemma m1 {M : Type} [Monoid M] (s si b : M) (h1 : si * s = 1) (h2 : s * si = 1) :
    s * (si * b * si) * s = b := by
  calc s * (si * b * si) * s = (s * si) * b * (si * s) := by simp only [mul_assoc]
    _ = b := by rw [h1, h2, one_mul, mul_one]

/-- The Riccati product of a conjugate `s y s` against `(s s)⁻¹ = si si`. -/
lemma m2 {M : Type} [Monoid M] (s si y : M) (h1 : si * s = 1) (h2 : s * si = 1) :
    s * y * s * (si * si) * (s * y * s) = s * (y * y) * s := by
  calc s * y * s * (si * si) * (s * y * s) = s * y * (s * si) * (si * s) * y * s := by
        simp only [mul_assoc]
    _ = s * (y * y) * s := by rw [h1, h2, mul_one, mul_one]; simp only [mul_assoc]

/-- Squaring a conjugate `si x si`. -/
lemma m3 {M : Type} [Monoid M] (si x : M) :
    (si * x * si) * (si * x * si) = si * (x * (si * si) * x) * si := by
  simp only [mul_assoc]

/-- The two forms of the Riccati equation agree when `x` and `a` are invertible. -/
lemma m4 {M : Type} [Monoid M] (x xi a ai b : M) (x1 : xi * x = 1) (x2 : x * xi = 1)
    (a1 : ai * a = 1) (a2 : a * ai = 1) : x * ai * x = b ↔ xi * a * xi * b = 1 := by
  constructor
  · intro h
    rw [← h]
    calc xi * a * xi * (x * ai * x) = xi * (a * ((xi * x) * ai)) * x := by simp only [mul_assoc]
      _ = 1 := by rw [x1, one_mul, a2, mul_one, x1]
  · intro h
    calc x * ai * x = x * ai * x * (xi * a * xi * b) := by rw [h, mul_one]
      _ = x * (ai * ((x * xi) * a)) * xi * b := by simp only [mul_assoc]
      _ = b := by rw [x2, one_mul, a1, mul_one, x2, one_mul]

end OMA.P_mo_312841

open scoped MatrixOrder ComplexOrder in
open OMA.P_mo_312841 in
theorem OMA.solution : type_of% @OMA.S_mo_312841.main := by
  intro n A B hA hB
  -- `S` is the positive definite square root of `A`.
  set S := CFC.sqrt A with hS
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg A
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSpsd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.1 hS0
  have hSH : star S = S := hSpsd.isHermitian
  have hSu : IsUnit S := (CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).2 hA.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hSu
  have hSi1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hSi2 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  have hSiH : star S⁻¹ = S⁻¹ := hSpsd.inv.isHermitian
  have hSiu : IsUnit S⁻¹ := (Matrix.isUnit_nonsing_inv_iff).2 hSu
  have hAinv : A⁻¹ = S⁻¹ * S⁻¹ := by rw [← hSS, Matrix.mul_inv_rev]
  -- `C = A^{-1/2} B A^{-1/2}` is positive definite, and `T` is its square root.
  set C := S⁻¹ * B * S⁻¹ with hC
  have hCpd : C.PosDef := by
    have := (Matrix.IsUnit.posDef_star_left_conjugate_iff hSiu).2 hB
    rwa [hSiH] at this
  set T := CFC.sqrt C with hT
  have hT0 : 0 ≤ T := CFC.sqrt_nonneg C
  have hTT : T * T = C := CFC.sqrt_mul_sqrt_self C hCpd.posSemidef.nonneg
  have hTu : IsUnit T := (CFC.isUnit_sqrt_iff C hCpd.posSemidef.nonneg).2 hCpd.isUnit
  have hTpd : T.PosDef := (Matrix.nonneg_iff_posSemidef.1 hT0).posDef_iff_isUnit.2 hTu
  have hG : OMA.S_mo_312841.geomMean A B = S * T * S := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- positive definiteness: a conjugate of the positive definite `T` by the invertible `S`
    rw [hG]
    have := (Matrix.IsUnit.posDef_star_left_conjugate_iff hSu).2 hTpd
    rwa [hSH] at this
  · -- the mean solves the Riccati equation
    rw [hG, hAinv, m2 S S⁻¹ T hSi1 hSi2, hTT, hC]
    exact m1 S S⁻¹ B hSi1 hSi2
  · -- uniqueness: `A^{-1/2} X A^{-1/2}` is a positive square root of `C`, hence equals `T`
    intro X hX hXB
    have hYpd : (S⁻¹ * X * S⁻¹).PosDef := by
      have := (Matrix.IsUnit.posDef_star_left_conjugate_iff hSiu).2 hX
      rwa [hSiH] at this
    have hYY : (S⁻¹ * X * S⁻¹) * (S⁻¹ * X * S⁻¹) = C := by
      rw [m3, ← hAinv, hXB]
    have hTY : T = S⁻¹ * X * S⁻¹ := CFC.sqrt_unique hYY hYpd.posSemidef.nonneg
    rw [hG, hTY]
    exact (m1 S S⁻¹ X hSi1 hSi2).symm
  · -- the two forms of the equation
    intro X hX
    have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).1 hX.isUnit
    have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
    exact m4 X X⁻¹ A A⁻¹ B (Matrix.nonsing_inv_mul X hXdet) (Matrix.mul_nonsing_inv X hXdet)
      (Matrix.nonsing_inv_mul A hAdet) (Matrix.mul_nonsing_inv A hAdet)
