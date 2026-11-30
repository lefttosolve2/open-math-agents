import OMAStatements.S_arxiv_2301_13351
import Mathlib

open Matrix
open scoped MatrixOrder

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_13351.main := by
  intro n _ _ M G Δt κ hM hG hΔt hκ
  dsimp only
  set S : Matrix n n ℝ := CFC.sqrt M
  set c : ℝ := (Δt * κ)⁻¹
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hM_psd : M.PosSemidef := hM.posSemidef
  have hM_nn : 0 ≤ M := Matrix.nonneg_iff_posSemidef.mpr hM_psd
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM_nn
  have hS_nn : 0 ≤ S := CFC.sqrt_nonneg M
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hS_nn
  have hS_symm : Sᵀ = S := by
    have := hS_psd.isHermitian
    simpa [Matrix.IsHermitian] using this
  have hS_unit : IsUnit S := by
    have hM_unit : IsUnit M := hM.isUnit
    rw [← hS_sq] at hM_unit
    exact isUnit_of_mul_isUnit_left hM_unit
  have hS_det_unit : IsUnit S.det := by
    obtain ⟨u, hu⟩ := hS_unit
    refine isUnit_iff_exists_inv.mpr ⟨(u⁻¹ : (Matrix n n ℝ)ˣ).val.det, ?_⟩
    rw [← Matrix.det_mul, ← hu, Units.mul_inv, Matrix.det_one]
  have hS_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det_unit
  have hMS : M * S⁻¹ = S := by
    rw [← hS_sq, Matrix.mul_assoc, hS_inv, Matrix.mul_one]
  have hconj : S * (1 + c • ((G⁻¹)ᵀ * M * G⁻¹ * M)) * S⁻¹ =
      1 + c • (S * (G⁻¹)ᵀ * M * G⁻¹ * S) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hS_inv,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    simp only [Matrix.mul_assoc, hMS]
  have hB_pd : (1 + c • (S * (G⁻¹)ᵀ * M * G⁻¹ * S)).PosDef := by
    have hterm_psd : (S * (G⁻¹)ᵀ * M * G⁻¹ * S).PosSemidef := by
      have h1 : S * (G⁻¹)ᵀ * M * G⁻¹ * S = (G⁻¹ * S)ᴴ * M * (G⁻¹ * S) := by
        rw [Matrix.conjTranspose_mul]
        have hS_H : Sᴴ = S := hS_psd.isHermitian
        have hG_H : (G⁻¹)ᴴ = (G⁻¹)ᵀ := by ext i j; simp
        rw [hS_H, hG_H]
        simp only [Matrix.mul_assoc]
      rw [h1]
      exact hM_psd.conjTranspose_mul_mul_same (G⁻¹ * S)
    have h1_pd : (1 : Matrix n n ℝ).PosDef := Matrix.PosDef.one
    exact h1_pd.add_posSemidef (hterm_psd.smul (le_of_lt hc_pos))
  exact ⟨hS_unit, hconj, hB_pd⟩
