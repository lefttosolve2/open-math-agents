import OMAStatements.S_mo_259813
import Mathlib

-- Credit: @Oceanswave

/-!
# Normalized Trace Weights and Commuting Modification for Positive Definite Matrices

For positive definite real matrices `A` and `B`, conjugating `A` by the orthogonal
eigenbasis `U` of `B` preserves positive definiteness and trace, yielding strictly positive
weights `w i` summing to `1` such that `tr(A B) / tr(A) = ∑ i, w i * λ_i(B)`. In particular,
`c = tr(A B) / tr(A) > 0`, so `B' = c • 1` is positive definite, commutes with `A`, and
satisfies `tr(A B') = tr(A B)`.
-/

open Matrix Unitary

theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by
  intro n _ _ _ A B hA hB
  dsimp only
  set U := hB.isHermitian.eigenvectorUnitary
  set A₁ : Matrix n n ℝ := conjStarAlgAut ℝ _ (star U) A
  have hA₁ : A₁.PosDef := by
    change (conjStarAlgAut ℝ _ (star U) A).PosDef
    rw [conjStarAlgAut_star_apply]
    exact (Unitary.isUnit_coe (U := U)).posDef_star_left_conjugate_iff.mpr hA
  have htrA : 0 < A.trace := by
    rw [Matrix.trace]
    exact Finset.sum_pos (fun i _ => hA.diag_pos) Finset.univ_nonempty
  have htrA₁ : A₁.trace = A.trace := by
    change (conjStarAlgAut ℝ _ (star U) A).trace = A.trace
    rw [conjStarAlgAut_star_apply, Matrix.trace_mul_cycle]
    simp
  have hw_pos : ∀ i : n, 0 < A₁ i i / A.trace := fun i => div_pos hA₁.diag_pos htrA
  have hw_sum : (∑ i : n, A₁ i i / A.trace) = 1 := by
    rw [← Finset.sum_div]
    change A₁.trace / A.trace = 1
    exact (div_eq_one_iff_eq htrA.ne').mpr htrA₁
  have htr_formula : (A * B).trace / A.trace =
      ∑ i : n, (A₁ i i / A.trace) * hB.isHermitian.eigenvalues i := by
    have hBdiag : conjStarAlgAut ℝ _ (star U) B = diagonal hB.isHermitian.eigenvalues := by
      simpa using hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    have hmul : (A₁ * conjStarAlgAut ℝ _ (star U) B).trace = (A * B).trace := by
      change (conjStarAlgAut ℝ _ (star U) A * conjStarAlgAut ℝ _ (star U) B).trace =
        (A * B).trace
      rw [← map_mul, conjStarAlgAut_star_apply, Matrix.trace_mul_cycle]
      simp
    have htrAB : (A * B).trace = ∑ i : n, A₁ i i * hB.isHermitian.eigenvalues i := by
      rw [← hmul, hBdiag]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    rw [htrAB, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨hw_pos, hw_sum, htr_formula, ?_⟩
  let c : ℝ := (A * B).trace / A.trace
  have hc : 0 < c := by
    change 0 < (A * B).trace / A.trace
    rw [htr_formula]
    exact Finset.sum_pos (fun i _ => mul_pos (hw_pos i) (hB.eigenvalues_pos i)) Finset.univ_nonempty
  refine ⟨c • (1 : Matrix n n ℝ), (Matrix.PosDef.one : (1 : Matrix n n ℝ).PosDef).smul hc, ?_, ?_⟩
  · rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  · rw [mul_smul_comm, mul_one, Matrix.trace_smul, smul_eq_mul]
    exact div_mul_cancel₀ _ htrA.ne'
