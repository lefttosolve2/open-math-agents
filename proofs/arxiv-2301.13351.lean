import OMAStatements.S_arxiv_2301_13351
import Mathlib

open Matrix
open scoped MatrixOrder

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_13351.main := by
  intro n _ _ M G Δt κ hM hG hΔ hκ
  intro S c A B
  have h0 : (0 : Matrix n n ℝ) ≤ M := hM.posSemidef.nonneg
  have hSS : S * S = M := CFC.sqrt_mul_sqrt_self M h0
  have hSpsd : S.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hST : Sᵀ = S := by
    have h := hSpsd.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hdetM : M.det ≠ 0 := hM.det_pos.ne'
  have hdetS : S.det ≠ 0 := by
    intro h
    apply hdetM
    rw [← hSS, Matrix.det_mul, h, zero_mul]
  have hSunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hdetS
  have hSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSunit
  refine ⟨(Matrix.isUnit_iff_isUnit_det S).mpr hSunit, ?_, ?_⟩
  · have key : S * ((G⁻¹)ᵀ * M * G⁻¹ * M) * S⁻¹ = S * (G⁻¹)ᵀ * M * G⁻¹ * S := by
      calc S * ((G⁻¹)ᵀ * M * G⁻¹ * M) * S⁻¹
          = S * ((G⁻¹)ᵀ * M * G⁻¹ * (S * S)) * S⁻¹ := by rw [hSS]
        _ = S * (G⁻¹)ᵀ * M * G⁻¹ * S * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
        _ = S * (G⁻¹)ᵀ * M * G⁻¹ * S := by rw [hSinv, Matrix.mul_one]
    show S * (1 + c • ((G⁻¹)ᵀ * M * G⁻¹ * M)) * S⁻¹ = 1 + c • (S * (G⁻¹)ᵀ * M * G⁻¹ * S)
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSinv, Matrix.mul_smul,
      Matrix.smul_mul, key]
  · have hc : (0 : ℝ) ≤ (Δt * κ)⁻¹ := by positivity
    have hK : S * (G⁻¹)ᵀ * M * G⁻¹ * S = (G⁻¹ * S)ᴴ * M * (G⁻¹ * S) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hST]
      simp only [Matrix.mul_assoc]
    have hpsd : (S * (G⁻¹)ᵀ * M * G⁻¹ * S).PosSemidef := by
      rw [hK]
      exact hM.posSemidef.conjTranspose_mul_mul_same _
    show (1 + c • (S * (G⁻¹)ᵀ * M * G⁻¹ * S)).PosDef
    exact Matrix.PosDef.one.add_posSemidef (hpsd.smul hc)
