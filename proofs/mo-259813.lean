import OMAStatements.S_mo_259813
import Mathlib

open Matrix Unitary in
theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by
  intro n _ _ _ A B hA hB U w
  set Um : Matrix n n ℝ := (U : Matrix n n ℝ) with hUm
  have hUU : star Um * Um = 1 := Unitary.coe_star_mul_self U
  have hUU' : Um * star Um = 1 := Unitary.coe_mul_star_self U
  set W : Matrix n n ℝ := star Um * A * Um with hW
  have hconj : conjStarAlgAut ℝ _ (star U) A = W := by
    simp [conjStarAlgAut_apply, W, Um]
  have hinj : Function.Injective Um.mulVec := by
    intro x y hxy
    have := congrArg (fun z => (star Um).mulVec z) hxy
    simpa [Matrix.mulVec_mulVec, hUU] using this
  have hWpos : W.PosDef := by
    have := hA.conjTranspose_mul_mul_same hinj
    simpa [W, Matrix.star_eq_conjTranspose] using this
  have htrA : 0 < A.trace := hA.trace_pos
  have htrW : W.trace = A.trace := by
    rw [hW, Matrix.trace_mul_cycle, hUU', one_mul]
  have hwdef : ∀ i, w i = W i i / A.trace := by
    intro i; simp only [w, hconj]
  set ev := hB.isHermitian.eigenvalues with hev
  have hBdec : B = Um * diagonal ev * star Um := by
    conv_lhs => rw [hB.isHermitian.spectral_theorem]
    simp [conjStarAlgAut_apply, Um]
    rfl
  have hevpos : ∀ i, 0 < ev i := hB.eigenvalues_pos
  clear_value ev
  have hAB : (A * B).trace = ∑ i, W i i * ev i := by
    rw [hBdec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc (star Um) A Um, ← hW]
    simp [Matrix.trace, Matrix.mul_diagonal]
  have hABpos : 0 < (A * B).trace := by
    rw [hAB]
    exact Finset.sum_pos (fun i _ => mul_pos hWpos.diag_pos (hevpos i))
      Finset.univ_nonempty
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · rw [hwdef]; exact div_pos hWpos.diag_pos htrA
  · simp only [hwdef, ← Finset.sum_div]
    rw [show ∑ i, W i i = W.trace from rfl, htrW, div_self htrA.ne']
  · simp only [hwdef, div_mul_eq_mul_div, ← Finset.sum_div, hAB]
  · refine ⟨((A * B).trace / A.trace) • (1 : Matrix n n ℝ),
      PosDef.one.smul (div_pos hABpos htrA), by simp, ?_⟩
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    field_simp
