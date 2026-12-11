import OMAStatements.S_mo_4721

open Matrix
open scoped ComplexOrder MatrixOrder

theorem OMA.solution : type_of% @OMA.S_mo_4721.main := by
  intro n H _
  constructor
  · rintro ⟨B, hB, hTrace⟩
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.posSemidef.nonneg
    have hGram : B = Cᴴ * C := hC
    have hUnit : IsUnit C := isUnit_of_mul_isUnit_right (hGram ▸ hB.isUnit)
    refine ⟨Cᴴ, hUnit.star, fun A hA => ?_⟩
    rw [conjTranspose_conjTranspose, trace_mul_cycle, trace_mul_cycle, Matrix.mul_assoc, ← hGram]
    exact hTrace A hA
  · rintro ⟨S, hS, hTrace⟩
    refine ⟨S * Sᴴ, PosDef.mul_conjTranspose_self S
      (vecMul_injective_iff_isUnit.mpr hS), fun A hA => ?_⟩
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    exact hTrace A hA
