import OMAStatements.S_mo_259813

/-!
# Proof for MathOverflow 259813

Proves `OMA.S_mo_259813.main` via unitary spectral diagonalization of `B` and a commuting
positive-definite scalar matrix matching `(A * B).trace`.
-/

open Matrix Unitary

/-- Normalized eigenbasis weights and a commuting trace-matching positive-definite matrix. -/
theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by
  intro n _ _ _ A B hA hB
  dsimp only
  set U := hB.isHermitian.eigenvectorUnitary
  set M := conjStarAlgAut ℝ _ (star U) A
  have hM_pd : M.PosDef := by
    simpa [M, conjStarAlgAut_apply] using isUnit_coe.posDef_star_left_conjugate_iff.mpr hA
  have htr_A : 0 < A.trace := hA.trace_pos
  have htr_M : M.trace = A.trace := by
    simp [M, conjStarAlgAut_apply, trace_mul_cycle]
  have hw_pos : ∀ i, 0 < M i i / A.trace := fun i => div_pos hM_pd.diag_pos htr_A
  have hw_sum : (∑ i, M i i / A.trace) = 1 := by
    rw [← Finset.sum_div]
    change M.trace / A.trace = 1
    rw [htr_M, div_self htr_A.ne']
  have htr_AB :
      (A * B).trace / A.trace = ∑ i, (M i i / A.trace) * hB.isHermitian.eigenvalues i := by
    have hspec :
        B = (U : Matrix n n ℝ) * diagonal hB.isHermitian.eigenvalues *
          star (U : Matrix n n ℝ) := by
      simpa [conjStarAlgAut_apply] using hB.isHermitian.spectral_theorem
    have htr : (A * B).trace = (M * diagonal hB.isHermitian.eigenvalues).trace := by
      conv_lhs => rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
      simp [M, conjStarAlgAut_apply, Matrix.mul_assoc]
    rw [htr, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Finset.sum_div, div_mul_eq_mul_div]
  refine ⟨hw_pos, hw_sum, htr_AB, ?_⟩
  set c : ℝ := (A * B).trace / A.trace
  have hc : 0 < c := by
    rw [show c = ∑ i, (M i i / A.trace) * hB.isHermitian.eigenvalues i from htr_AB]
    exact Finset.sum_pos (fun i _ => mul_pos (hw_pos i) (hB.eigenvalues_pos i))
      Finset.univ_nonempty
  have hB'_diag : c • (1 : Matrix n n ℝ) = diagonal (fun _ => c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  refine ⟨c • (1 : Matrix n n ℝ), ?_, ?_, ?_⟩
  · rw [hB'_diag]
    exact Matrix.PosDef.diagonal (fun _ => hc)
  · simp
  · simp [c, Matrix.trace_smul, smul_eq_mul, div_mul_cancel₀ _ htr_A.ne']
