import OMAStatements.S_mo_312841
import Mathlib

open scoped MatrixOrder ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_312841.main := by
  intro n A B hA hB
  have hSpd : (CFC.sqrt A).PosDef := Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt A hA.isStrictlyPositive)
  have hSS : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hG : OMA.S_mo_312841.geomMean A B = CFC.sqrt A *
      CFC.sqrt ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A := rfl
  generalize CFC.sqrt A = S at hSpd hSS hG
  have hSh : S.conjTranspose = S := hSpd.isHermitian.eq
  have hSu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSpd.isUnit
  have hSiu : IsUnit S⁻¹.det := Matrix.isUnit_nonsing_inv_det S hSu
  have hinjS : Function.Injective S.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hSpd.isUnit
  have hinjSi : Function.Injective S⁻¹.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hSiu)
  have hAinv : A⁻¹ = S⁻¹ * S⁻¹ := by rw [← hSS, Matrix.mul_inv_rev]
  have hSinvh : (S⁻¹).conjTranspose = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hSh]
  have hMpd : (S⁻¹ * B * S⁻¹).PosDef := by
    have := hB.conjTranspose_mul_mul_same hinjSi
    rwa [hSinvh] at this
  have hRpd : (CFC.sqrt (S⁻¹ * B * S⁻¹)).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt _ hMpd.isStrictlyPositive)
  have hRR : CFC.sqrt (S⁻¹ * B * S⁻¹) * CFC.sqrt (S⁻¹ * B * S⁻¹) = S⁻¹ * B * S⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ hMpd.posSemidef.nonneg
  have hRu : ∀ Y : Matrix (Fin n) (Fin n) ℂ, Y * Y = S⁻¹ * B * S⁻¹ → 0 ≤ Y →
      CFC.sqrt (S⁻¹ * B * S⁻¹) = Y := fun Y h1 h2 => CFC.sqrt_unique h1 h2
  generalize CFC.sqrt (S⁻¹ * B * S⁻¹) = R at hRpd hRR hG hRu
  rw [hG]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hRpd.conjTranspose_mul_mul_same hinjS
    rwa [hSh] at this
  · rw [hAinv]
    have e : S * R * S * (S⁻¹ * S⁻¹) * (S * R * S) = S * ((R * R) * S) := by
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hSu,
        Matrix.nonsing_inv_mul_cancel_left _ _ hSu]
    rw [e, hRR]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hSu,
      Matrix.nonsing_inv_mul _ hSu, Matrix.mul_one]
  · intro X hX hXe
    have hYpd : (S⁻¹ * X * S⁻¹).PosDef := by
      have := hX.conjTranspose_mul_mul_same hinjSi
      rwa [hSinvh] at this
    have hYY : (S⁻¹ * X * S⁻¹) * (S⁻¹ * X * S⁻¹) = S⁻¹ * B * S⁻¹ := by
      rw [← hXe, hAinv]
      simp only [Matrix.mul_assoc]
    have hRY : R = S⁻¹ * X * S⁻¹ := hRu _ hYY hYpd.posSemidef.nonneg
    rw [hRY]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hSu,
      Matrix.nonsing_inv_mul _ hSu, Matrix.mul_one]
  · intro X hX
    have hXu : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
    have hAu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    constructor
    · intro h
      rw [← h]
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hXu,
        Matrix.mul_nonsing_inv_cancel_left _ _ hAu, Matrix.nonsing_inv_mul _ hXu]
    · intro h
      rw [← Matrix.inv_eq_right_inv h, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
        Matrix.nonsing_inv_nonsing_inv _ hXu, Matrix.mul_assoc]
