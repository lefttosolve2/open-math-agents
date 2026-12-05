import OMAStatements.S_mo_259813
import Mathlib

open Matrix Unitary in
theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by
  intro n _ _ _ A B hA hB U w
  obtain ⟨V, hV⟩ : ∃ V : Matrix n n ℝ, V = (U : Matrix n n ℝ) := ⟨_, rfl⟩
  have h1 : V * star V = 1 := by rw [hV]; exact Unitary.coe_mul_star_self U
  have h2 : star V * V = 1 := by rw [hV]; exact Unitary.coe_star_mul_self U
  obtain ⟨C, hC⟩ : ∃ C : Matrix n n ℝ, C = star V * A * V := ⟨_, rfl⟩
  have hw : ∀ i, w i = C i i / A.trace := by
    intro i
    simp only [w, conjStarAlgAut_star_apply, hC, hV]
  have hCpos : C.PosDef := by
    rw [hC, Matrix.star_eq_conjTranspose]
    refine hA.conjTranspose_mul_mul_same ?_
    refine Function.LeftInverse.injective (g := (star V).mulVec) fun x => ?_
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have htA : 0 < A.trace := hA.trace_pos
  have htC : C.trace = A.trace := by
    rw [hC, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hAB : (A * B).trace = ∑ i, C i i * hB.isHermitian.eigenvalues i := by
    have hBs := hB.isHermitian.spectral_theorem
    rw [conjStarAlgAut_apply] at hBs
    have e := congrArg (fun X => (A * X).trace) hBs
    beta_reduce at e
    rw [e, ← hV, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hC]
    simp [Matrix.trace, Matrix.mul_diagonal]
  have hABpos : 0 < (A * B).trace := by
    rw [hAB]
    exact Finset.sum_pos (fun i _ => mul_pos hCpos.diag_pos (hB.eigenvalues_pos i)) Finset.univ_nonempty
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · rw [hw]
    exact div_pos hCpos.diag_pos htA
  · simp only [hw]
    rw [← Finset.sum_div]
    have : ∑ i, C i i = C.trace := rfl
    rw [this, htC, div_self htA.ne']
  · simp only [hw]
    rw [hAB, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  · refine ⟨((A * B).trace / A.trace) • (1 : Matrix n n ℝ), Matrix.PosDef.one.smul (div_pos hABpos htA), ?_, ?_⟩
    · simp
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, div_mul_cancel₀ _ htA.ne']
