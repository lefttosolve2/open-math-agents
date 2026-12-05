import OMAStatements.S_mo_259813
open Matrix Unitary
open OMA.S_mo_259813
namespace OMAAux_S_mo_259813

theorem main_aux : ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (A B : Matrix n n ℝ) (hA : A.PosDef) (hB : B.PosDef),
    let U := hB.isHermitian.eigenvectorUnitary
    let w := fun i => (conjStarAlgAut ℝ _ (star U) A) i i / A.trace
    (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      (A * B).trace / A.trace = ∑ i, w i * hB.isHermitian.eigenvalues i ∧
      (∃ B' : Matrix n n ℝ, B'.PosDef ∧ A * B' = B' * A ∧
        (A * B').trace = (A * B).trace)  := by
  intro n _ _ _ A B hA hB U w
  have trconj : ∀ (V : Matrix.unitaryGroup n ℝ) (M : Matrix n n ℝ),
      (Unitary.conjStarAlgAut ℝ _ V M).trace = M.trace := by
    intro V M
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have pd : ∀ (V : Matrix.unitaryGroup n ℝ) (M : Matrix n n ℝ), M.PosDef →
      (Unitary.conjStarAlgAut ℝ _ V M).PosDef := by
    intro V M hM
    rw [Unitary.conjStarAlgAut_apply]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe (U := V))).mpr hM
  have trA : 0 < A.trace := hA.trace_pos
  have trdiag : ∀ (d : n → ℝ) (M : Matrix n n ℝ), (M * Matrix.diagonal d).trace = ∑ i, M i i * d i := by
    intro d M
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, Matrix.mul_diagonal]
  set C := Unitary.conjStarAlgAut ℝ _ (star U) A with hC
  have Cpd : C.PosDef := pd _ _ hA
  have wpos : ∀ i, 0 < w i := fun i => div_pos Cpd.diag_pos trA
  have wsum : ∑ i, w i = 1 := by
    show ∑ i, C i i / A.trace = 1
    rw [← Finset.sum_div]
    have : ∑ i, C i i = A.trace := trconj (star U) A
    rw [this, div_self trA.ne']
  have specB : Unitary.conjStarAlgAut ℝ _ (star U) B = Matrix.diagonal hB.isHermitian.eigenvalues := by
    have h := hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    exact h
  have trAB : (A * B).trace = ∑ i, C i i * hB.isHermitian.eigenvalues i := by
    rw [← trconj (star U) (A * B), map_mul, ← hC, specB, trdiag]
  refine ⟨wpos, wsum, ?_, ?_⟩
  · rw [trAB, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      show C i i * _ / A.trace = C i i / A.trace * _
      rw [div_mul_eq_mul_div]
  · set V := hA.isHermitian.eigenvectorUnitary with hV
    set α := hA.isHermitian.eigenvalues with hα
    have specA : Unitary.conjStarAlgAut ℝ _ (star V) A = Matrix.diagonal α :=
      hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    set M := Unitary.conjStarAlgAut ℝ _ (star V) B with hM
    have Mpd : M.PosDef := pd _ _ hB
    set D := Matrix.diagonal (fun i => M i i) with hD
    have Dpd : D.PosDef := Matrix.PosDef.diagonal fun i => Mpd.diag_pos
    have back : ∀ X : Matrix n n ℝ,
        Unitary.conjStarAlgAut ℝ _ (star V) (Unitary.conjStarAlgAut ℝ _ V X) = X := by
      intro X
      rw [← Unitary.conjStarAlgAut_symm]
      exact StarAlgEquiv.symm_apply_apply _ X
    have fwd : ∀ X : Matrix n n ℝ,
        Unitary.conjStarAlgAut ℝ _ V (Unitary.conjStarAlgAut ℝ _ (star V) X) = X := by
      intro X
      rw [← Unitary.conjStarAlgAut_symm]
      exact StarAlgEquiv.apply_symm_apply _ X
    set B' := Unitary.conjStarAlgAut ℝ _ V D with hB'
    have eA : A = Unitary.conjStarAlgAut ℝ _ V (Matrix.diagonal α) := by rw [← specA, fwd]
    refine ⟨B', pd _ _ Dpd, ?_, ?_⟩
    · rw [eA, hB', ← map_mul, ← map_mul, hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 2
      funext i
      exact mul_comm _ _
    · have t1 : (A * B').trace = ∑ i, α i * M i i := by
        rw [← trconj (star V) (A * B'), map_mul, specA, hB', back, hD, Matrix.diagonal_mul_diagonal,
          Matrix.trace_diagonal]
      have t2 : (A * B).trace = ∑ i, α i * M i i := by
        rw [← trconj (star V) (A * B), map_mul, specA, ← hM]
        exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, Matrix.diagonal_mul]
      rw [t1, t2]
end OMAAux_S_mo_259813

theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by exact @OMAAux_S_mo_259813.main_aux
