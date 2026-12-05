import OMAStatements.S_mo_259813
import Mathlib

namespace OMA.P_mo_259813

open Matrix Unitary

/-- Positive-definite matrix trace identity in the eigenbasis of `B`, plus existence of a
commuting positive-definite matrix `B'` (obtained by diagonalizing `B` in the eigenbasis of `A`
and zeroing off-diagonal entries) with `(A * B').trace = (A * B).trace`. -/
theorem solution : ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (A B : Matrix n n ℝ) (hA : A.PosDef) (hB : B.PosDef),
    let U := hB.isHermitian.eigenvectorUnitary
    let w := fun i => (conjStarAlgAut ℝ _ (star U) A) i i / A.trace
    (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      (A * B).trace / A.trace = ∑ i, w i * hB.isHermitian.eigenvalues i ∧
      (∃ B' : Matrix n n ℝ, B'.PosDef ∧ A * B' = B' * A ∧
        (A * B').trace = (A * B).trace) := by
  intro n _ _ _ A B hA hB U w
  -- Helper: unitary conjugation preserves `PosDef` and `trace`.
  have hconj_posDef : ∀ (M : Matrix n n ℝ) (hM : M.PosDef) (Q : Matrix.unitaryGroup n ℝ),
      (conjStarAlgAut ℝ _ Q M).PosDef := by
    intro M hM Q
    have heq : conjStarAlgAut ℝ _ Q M = (Q : Matrix n n ℝ) * M * (Q : Matrix n n ℝ)ᴴ := rfl
    rw [heq]
    have hmul := hM.mul_mul_conjTranspose_same (B := (Q : Matrix n n ℝ)) (by
      intro v₁ v₂ hv
      have hunit : (Q : Matrix n n ℝ) * (Q : Matrix n n ℝ)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp Q.property
      have h1 : v₁ ᵥ* (Q : Matrix n n ℝ) ᵥ* (Q : Matrix n n ℝ)ᴴ = v₁ := by
        rw [Matrix.vecMul_vecMul, hunit, Matrix.vecMul_one]
      have h2 : v₂ ᵥ* (Q : Matrix n n ℝ) ᵥ* (Q : Matrix n n ℝ)ᴴ = v₂ := by
        rw [Matrix.vecMul_vecMul, hunit, Matrix.vecMul_one]
      have hv' : v₁ ᵥ* (Q : Matrix n n ℝ) = v₂ ᵥ* (Q : Matrix n n ℝ) := hv
      rw [← h1, ← h2, hv'])
    simpa [Matrix.conjTranspose_conjTranspose] using hmul
  have hconj_trace : ∀ (M : Matrix n n ℝ) (Q : Matrix.unitaryGroup n ℝ),
      (conjStarAlgAut ℝ _ Q M).trace = M.trace := by
    intro M Q
    change ((Q : Matrix n n ℝ) * M * (Q : Matrix n n ℝ)ᴴ).trace = M.trace
    have hQ : (Q : Matrix n n ℝ)ᴴ * (Q : Matrix n n ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp Q.property
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  -- Positivity of diagonal entries and trace of a `PosDef` matrix.
  have hdiag_pos : ∀ (M : Matrix n n ℝ), M.PosDef → ∀ i, 0 < M i i := by
    intro M hM i
    have hpos := hM.2 (x := Finsupp.single i (1 : ℝ)) (Finsupp.single_ne_zero.mpr one_ne_zero)
    simpa [Finsupp.sum_single_index] using hpos
  have hA_tr_pos : 0 < A.trace := by
    rw [Matrix.trace]
    exact Finset.sum_pos (fun i _ => hdiag_pos A hA i) Finset.univ_nonempty
  have hA_tr_ne : A.trace ≠ 0 := ne_of_gt hA_tr_pos
  -- Let `A' = Uᴴ * A * U = conjStarAlgAut (star U) A`.
  let A' : Matrix n n ℝ := conjStarAlgAut ℝ _ (star U) A
  have hA'_pd : A'.PosDef := hconj_posDef A hA (star U)
  have hA'_tr : A'.trace = A.trace := hconj_trace A (star U)
  -- Part 1: `∀ i, 0 < w i`.
  have hw_pos : ∀ i, 0 < w i := fun i => div_pos (hdiag_pos A' hA'_pd i) hA_tr_pos
  -- Part 2: `∑ i, w i = 1`.
  have hw_sum : ∑ i, w i = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    change A'.trace / A.trace = 1
    rw [hA'_tr, div_self hA_tr_ne]
  -- Part 3: `(A * B).trace / A.trace = ∑ i, w i * hB.isHermitian.eigenvalues i`.
  have hAB_tr : (A * B).trace / A.trace = ∑ i, w i * hB.isHermitian.eigenvalues i := by
    have hB_spec : B = (U : Matrix n n ℝ) * diagonal hB.isHermitian.eigenvalues * (U : Matrix n n ℝ)ᴴ := by
      have hs := hB.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      exact hs
    have hA'_eq : A' = (U : Matrix n n ℝ)ᴴ * A * (U : Matrix n n ℝ) := by
      change (U : Matrix n n ℝ)ᴴ * A * (U : Matrix n n ℝ)ᴴᴴ = _
      rw [Matrix.conjTranspose_conjTranspose]
    have htr : (A * B).trace = (A' * diagonal hB.isHermitian.eigenvalues).trace := by
      calc (A * B).trace
          = (A * ((U : Matrix n n ℝ) * diagonal hB.isHermitian.eigenvalues * (U : Matrix n n ℝ)ᴴ)).trace := by
              conv_lhs => rw [hB_spec]
        _ = ((U : Matrix n n ℝ)ᴴ * (A * ((U : Matrix n n ℝ) * diagonal hB.isHermitian.eigenvalues))).trace := by
              rw [← Matrix.mul_assoc A, Matrix.trace_mul_comm]
        _ = (((U : Matrix n n ℝ)ᴴ * A * (U : Matrix n n ℝ)) * diagonal hB.isHermitian.eigenvalues).trace := by
              simp only [Matrix.mul_assoc]
        _ = (A' * diagonal hB.isHermitian.eigenvalues).trace := by rw [← hA'_eq]
    rw [htr]
    dsimp only [w]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    change (A' * diagonal hB.isHermitian.eigenvalues).trace = ∑ i, A' i i * hB.isHermitian.eigenvalues i
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal]
  -- Part 4: Construct `B'` by zeroing off-diagonals of `B` in `A`'s eigenbasis `V`.
  refine ⟨hw_pos, hw_sum, hAB_tr, ?_⟩
  let V := hA.isHermitian.eigenvectorUnitary
  let Btilde : Matrix n n ℝ := conjStarAlgAut ℝ _ (star V) B
  have hBtilde_pd : Btilde.PosDef := hconj_posDef B hB (star V)
  let d : n → ℝ := fun i => Btilde i i
  have hd_pos : ∀ i, 0 < d i := fun i => hdiag_pos Btilde hBtilde_pd i
  let D : Matrix n n ℝ := diagonal d
  have hD_pd : D.PosDef := Matrix.PosDef.diagonal hd_pos
  let B' : Matrix n n ℝ := conjStarAlgAut ℝ _ V D
  have hB'_pd : B'.PosDef := hconj_posDef D hD_pd V
  have hA_spec : A = (V : Matrix n n ℝ) * diagonal hA.isHermitian.eigenvalues * (V : Matrix n n ℝ)ᴴ := by
    have hs := hA.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hB'_eq : B' = (V : Matrix n n ℝ) * D * (V : Matrix n n ℝ)ᴴ := rfl
  have hV_mul : (V : Matrix n n ℝ)ᴴ * (V : Matrix n n ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.property
  have hcomm : A * B' = B' * A := by
    rw [hA_spec, hB'_eq]
    have hdiag_comm : diagonal hA.isHermitian.eigenvalues * D = D * diagonal hA.isHermitian.eigenvalues := by
      dsimp only [D]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; ring
    calc (V : Matrix n n ℝ) * diagonal hA.isHermitian.eigenvalues * (V : Matrix n n ℝ)ᴴ *
          ((V : Matrix n n ℝ) * D * (V : Matrix n n ℝ)ᴴ)
        = (V : Matrix n n ℝ) * diagonal hA.isHermitian.eigenvalues *
          (((V : Matrix n n ℝ)ᴴ * (V : Matrix n n ℝ)) * D) * (V : Matrix n n ℝ)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (V : Matrix n n ℝ) * (diagonal hA.isHermitian.eigenvalues * D) * (V : Matrix n n ℝ)ᴴ := by
            rw [hV_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = (V : Matrix n n ℝ) * (D * diagonal hA.isHermitian.eigenvalues) * (V : Matrix n n ℝ)ᴴ := by
            rw [hdiag_comm]
      _ = (V : Matrix n n ℝ) * D * (((V : Matrix n n ℝ)ᴴ * (V : Matrix n n ℝ)) *
          diagonal hA.isHermitian.eigenvalues) * (V : Matrix n n ℝ)ᴴ := by
            rw [hV_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = (V : Matrix n n ℝ) * D * (V : Matrix n n ℝ)ᴴ *
          ((V : Matrix n n ℝ) * diagonal hA.isHermitian.eigenvalues * (V : Matrix n n ℝ)ᴴ) := by
            simp only [Matrix.mul_assoc]
  have htr_eq : (A * B').trace = (A * B).trace := by
    have hBtilde_eq : Btilde = (V : Matrix n n ℝ)ᴴ * B * (V : Matrix n n ℝ) := by
      change (V : Matrix n n ℝ)ᴴ * B * (V : Matrix n n ℝ)ᴴᴴ = _
      rw [Matrix.conjTranspose_conjTranspose]
    have h1 : (A * B').trace = (diagonal hA.isHermitian.eigenvalues * D).trace := by
      conv_lhs => rw [hA_spec, hB'_eq]
      calc ((V : Matrix n n ℝ) * diagonal hA.isHermitian.eigenvalues * (V : Matrix n n ℝ)ᴴ *
            ((V : Matrix n n ℝ) * D * (V : Matrix n n ℝ)ᴴ)).trace
          = ((V : Matrix n n ℝ) * (diagonal hA.isHermitian.eigenvalues * D) * (V : Matrix n n ℝ)ᴴ).trace := by
              congr 1
              calc (V : Matrix n n ℝ) * diagonal hA.isHermitian.eigenvalues * (V : Matrix n n ℝ)ᴴ *
                    ((V : Matrix n n ℝ) * D * (V : Matrix n n ℝ)ᴴ)
                  = (V : Matrix n n ℝ) * diagonal hA.isHermitian.eigenvalues *
                    (((V : Matrix n n ℝ)ᴴ * (V : Matrix n n ℝ)) * D) * (V : Matrix n n ℝ)ᴴ := by
                      simp only [Matrix.mul_assoc]
                _ = (V : Matrix n n ℝ) * (diagonal hA.isHermitian.eigenvalues * D) * (V : Matrix n n ℝ)ᴴ := by
                      rw [hV_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = (diagonal hA.isHermitian.eigenvalues * D).trace := by
              rw [Matrix.trace_mul_cycle, hV_mul, Matrix.one_mul]
    have h2 : (A * B).trace = (diagonal hA.isHermitian.eigenvalues * Btilde).trace := by
      conv_lhs => rw [hA_spec]
      calc ((V : Matrix n n ℝ) * diagonal hA.isHermitian.eigenvalues * (V : Matrix n n ℝ)ᴴ * B).trace
          = ((V : Matrix n n ℝ) * (diagonal hA.isHermitian.eigenvalues * ((V : Matrix n n ℝ)ᴴ * B))).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((diagonal hA.isHermitian.eigenvalues * ((V : Matrix n n ℝ)ᴴ * B)) * (V : Matrix n n ℝ)).trace :=
              Matrix.trace_mul_comm _ _
        _ = (diagonal hA.isHermitian.eigenvalues * ((V : Matrix n n ℝ)ᴴ * B * (V : Matrix n n ℝ))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (diagonal hA.isHermitian.eigenvalues * Btilde).trace := by rw [← hBtilde_eq]
    rw [h1, h2]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, d, Matrix.diagonal]
  exact ⟨B', hB'_pd, hcomm, htr_eq⟩

end OMA.P_mo_259813

theorem OMA.solution : type_of% @OMA.S_mo_259813.main :=
  OMA.P_mo_259813.solution
