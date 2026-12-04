import OMAStatements.S_mo_129909
import Mathlib

/-! Expanding the determinant along its first column writes w as a combination of the v's with coefficients
± (minors that do not involve i); at a coordinate j l the matrix has two equal columns. -/

theorem OMA.solution : type_of% @OMA.S_mo_129909.main := by
  intro R _ k m v j
  constructor
  · have hw : OMA.S_mo_129909.detVec v j = ∑ r : Fin (k + 1),
        ((-1) ^ (r : ℕ) * Matrix.det (Matrix.of fun r' c => v (r.succAbove r') (j c))) • v r := by
      funext i
      simp only [OMA.S_mo_129909.detVec]
      rw [Matrix.det_succ_column_zero]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsub : (Matrix.of fun r c => v r ((Fin.cons i j : Fin (k + 1) → Fin m) c)).submatrix
          r.succAbove Fin.succ = Matrix.of fun r' c => v (r.succAbove r') (j c) := by
        ext a b
        simp [Fin.cons_succ]
      rw [hsub]
      simp only [Matrix.of_apply, Fin.cons_zero]
      ring
    rw [hw]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · intro l
    simp only [OMA.S_mo_129909.detVec]
    apply Matrix.det_zero_of_column_eq (Fin.succ_ne_zero l).symm
    intro r
    simp [Fin.cons_succ, Fin.cons_zero]
