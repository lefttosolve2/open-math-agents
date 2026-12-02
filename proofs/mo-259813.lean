import OMAStatements.S_mo_259813
import Mathlib

open Matrix Unitary

theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by
  intro n _ _ _ A B hA hB U w
  obtain ⟨V, hV⟩ : ∃ V : Matrix n n ℝ, V = (U : Matrix n n ℝ) := ⟨_, rfl⟩
  have hVV : V * star V = 1 := by
    rw [hV]
    exact Unitary.coe_mul_star_self U
  have hVV' : star V * V = 1 := by
    rw [hV]
    exact Unitary.coe_star_mul_self U
  have hVunit : IsUnit V := ⟨⟨V, star V, hVV, hVV'⟩, rfl⟩
  have hN : (conjStarAlgAut ℝ (Matrix n n ℝ) (star U)) A = star V * A * V := by
    rw [conjStarAlgAut_star_apply, hV]
  have hNpos : (star V * A * V).PosDef := hVunit.posDef_star_left_conjugate_iff.2 hA
  have htrA : 0 < A.trace := hA.trace_pos
  have hw : ∀ i, w i = (star V * A * V) i i / A.trace := by
    intro i
    show (conjStarAlgAut ℝ (Matrix n n ℝ) (star U)) A i i / A.trace = _
    rw [hN]
  have hwpos : ∀ i, 0 < w i := by
    intro i
    rw [hw i]
    exact div_pos hNpos.diag_pos htrA
  have htrN : (star V * A * V).trace = A.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  have hsum : ∑ i, w i = 1 := by
    rw [Finset.sum_congr rfl fun i _ => hw i, ← Finset.sum_div]
    have h1 : ∑ i, (star V * A * V) i i = (star V * A * V).trace := rfl
    rw [h1, htrN, div_self htrA.ne']
  have hspec : B = V * diagonal hB.isHermitian.eigenvalues * star V := by
    have h := hB.isHermitian.spectral_theorem
    rw [conjStarAlgAut_apply] at h
    rw [hV]
    have e : (RCLike.ofReal ∘ hB.isHermitian.eigenvalues : n → ℝ) = hB.isHermitian.eigenvalues := by
      funext i
      rfl
    rw [e] at h
    exact h
  have htr : (A * B).trace = ∑ i, (star V * A * V) i i * hB.isHermitian.eigenvalues i := by
    have h1 : A * B = (A * V * diagonal hB.isHermitian.eigenvalues) * star V := by
      have h0 := congrArg (fun X => A * X) hspec
      simp only [← Matrix.mul_assoc] at h0
      exact h0
    rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  have h3 : (A * B).trace / A.trace = ∑ i, w i * hB.isHermitian.eigenvalues i := by
    rw [htr, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw i]
    ring
  have hcpos : 0 < (A * B).trace / A.trace := by
    rw [h3]
    exact Finset.sum_pos (fun i _ => mul_pos (hwpos i) (hB.eigenvalues_pos i)) Finset.univ_nonempty
  refine ⟨hwpos, hsum, h3, ((A * B).trace / A.trace) • (1 : Matrix n n ℝ), ?_, ?_, ?_⟩
  · exact Matrix.PosDef.one.smul hcpos
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, div_mul_cancel₀ _ htrA.ne']
