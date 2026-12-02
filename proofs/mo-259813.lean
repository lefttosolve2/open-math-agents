import OMAStatements.S_mo_259813
import Mathlib

open Matrix Unitary in
theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by
  intro n _ _ _ A B hA hB U w
  set M : Matrix n n ℝ := (star U : Matrix n n ℝ) * A * (U : Matrix n n ℝ) with hMdef
  have hwM : ∀ i, w i = M i i / A.trace := by
    intro i
    simp only [w, conjStarAlgAut_star_apply, M]
  have htrA : 0 < A.trace := hA.trace_pos
  have hUU : (U : Matrix n n ℝ) * (star U : Matrix n n ℝ) = 1 := by
    simp
  have hMpos : M.PosDef := by
    have hinj : Function.Injective (U : Matrix n n ℝ).mulVec := by
      intro x y hxy
      have := congrArg (fun v => (star U : Matrix n n ℝ) *ᵥ v) hxy
      simp only [mulVec_mulVec] at this
      have h1 : (star U : Matrix n n ℝ) * (U : Matrix n n ℝ) = 1 := by simp
      simpa [h1] using this
    have := hA.conjTranspose_mul_mul_same hinj
    simpa [M, Unitary.coe_star, star_eq_conjTranspose] using this
  have htrM : M.trace = A.trace := by
    simp only [M]
    rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  have hspec := hB.isHermitian.spectral_theorem (𝕜 := ℝ)
  have htrAB : (A * B).trace = ∑ i, M i i * hB.isHermitian.eigenvalues i := by
    conv_lhs => rw [hspec]
    rw [conjStarAlgAut_apply]
    have : A * ((U : Matrix n n ℝ) * diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) *
        (star U : Matrix n n ℝ)) =
        (A * (U : Matrix n n ℝ) * diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues)) *
        (star U : Matrix n n ℝ) := by simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc]
    rw [← hMdef]
    simp [Matrix.trace, Matrix.mul_diagonal]
  have hsum : (A * B).trace / A.trace = ∑ i, w i * hB.isHermitian.eigenvalues i := by
    rw [htrAB, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hwM]; ring
  have hwpos : ∀ i, 0 < w i := fun i => by
    rw [hwM]; exact div_pos hMpos.diag_pos htrA
  refine ⟨hwpos, ?_, hsum, ?_⟩
  · simp only [hwM]
    rw [← Finset.sum_div]
    have : (∑ i, M i i) = M.trace := rfl
    rw [this, htrM, div_self htrA.ne']
  · set c := (A * B).trace / A.trace with hc
    have hcpos : 0 < c := by
      rw [hsum]
      exact Finset.sum_pos (fun i _ => mul_pos (hwpos i) (hB.eigenvalues_pos i))
        Finset.univ_nonempty
    refine ⟨c • (1 : Matrix n n ℝ), ?_, ?_, ?_⟩
    · have h1 : (1 : Matrix n n ℝ).PosDef := PosDef.one
      have := h1.smul hcpos
      exact this
    · simp
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hc, smul_eq_mul]
      field_simp
