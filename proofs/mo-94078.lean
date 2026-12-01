import OMAStatements.S_mo_94078
import Mathlib

open OMA.S_mo_94078
open scoped Matrix.Norms.Operator NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_94078.main := by
  intro n _ A D
  have hn (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
      ‖squaredMagnitudes A i j‖₊ = ‖A i j‖₊ ^ 2 := by
    exact Subtype.ext (by simp [squaredMagnitudes])
  refine ⟨?_, ?_, ?_⟩
  · have h := spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) (squaredMagnitudes A)
    simpa only [Matrix.linfty_opNNNorm_def, hn] using h
  · intro j
    simp only [hn]
  · intro j
    have hmul (i : Fin n) :
        ‖(squaredMagnitudes A * squaredMagnitudes D) i j‖₊ =
          ∑ k, ‖A i k‖₊ ^ 2 * ‖D k j‖₊ ^ 2 := by
      let w : Fin n → ℝ≥0 := fun k => ‖A i k‖₊ ^ 2 * ‖D k j‖₊ ^ 2
      have he : (squaredMagnitudes A * squaredMagnitudes D) i j =
          (((∑ k, w k : ℝ≥0) : ℝ) : ℂ) := by
        rw [Matrix.mul_apply, NNReal.coe_sum, Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro k _
        change ((↑(‖A i k‖₊ ^ 2 : ℝ≥0) : ℝ) : ℂ) *
            ((↑(‖D k j‖₊ ^ 2 : ℝ≥0) : ℝ) : ℂ) = ((w k : ℝ) : ℂ)
        rw [← Complex.ofReal_mul]
        rfl
      rw [he]
      apply Subtype.ext
      change ‖(((∑ k, w k : ℝ≥0) : ℝ) : ℂ)‖ = ((∑ k, w k : ℝ≥0) : ℝ)
      rw [Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    simp only [hmul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_comm]
