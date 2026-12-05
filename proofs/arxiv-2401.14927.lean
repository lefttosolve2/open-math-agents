import OMAStatements.S_arxiv_2401_14927
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_14927.main := by
  intro n a _
  have hsym : (OMA.S_arxiv_2401_14927.reducedLaplacian a).transpose =
      OMA.S_arxiv_2401_14927.reducedLaplacian a := by
    unfold OMA.S_arxiv_2401_14927.reducedLaplacian
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hpsd : (OMA.S_arxiv_2401_14927.reducedLaplacian a).PosSemidef := by
    unfold OMA.S_arxiv_2401_14927.reducedLaplacian
    have h1 : (Matrix.diagonal
        (fun e : OMA.S_arxiv_2401_14927.VertexPair n => (a e : ℝ))).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun e => Nat.cast_nonneg (a e))
    have h2 := h1.mul_mul_conjTranspose_same (OMA.S_arxiv_2401_14927.incidence n)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h2
    exact h2
  have hd : 0 ≤ (OMA.S_arxiv_2401_14927.reducedLaplacian a).det := hpsd.det_nonneg
  have hP : OMA.S_arxiv_2401_14927.graphPolynomial a =
      (1 + Polynomial.X) ^ n *
        Polynomial.C (OMA.S_arxiv_2401_14927.reducedLaplacian a).det := by
    unfold OMA.S_arxiv_2401_14927.graphPolynomial
    dsimp only
    rw [← Matrix.transpose_map, hsym]
    have h3 : ((OMA.S_arxiv_2401_14927.reducedLaplacian a).map
          (Polynomial.C : ℝ →+* Polynomial ℝ)) +
        (Polynomial.X : Polynomial ℝ) • ((OMA.S_arxiv_2401_14927.reducedLaplacian a).map
          (Polynomial.C : ℝ →+* Polynomial ℝ)) =
        (1 + Polynomial.X : Polynomial ℝ) • ((OMA.S_arxiv_2401_14927.reducedLaplacian a).map
          (Polynomial.C : ℝ →+* Polynomial ℝ)) := by
      rw [add_smul, one_smul]
    rw [h3, Matrix.det_smul, Fintype.card_fin, RingHom.map_det]
    rfl
  have hcoeff : ∀ k, (OMA.S_arxiv_2401_14927.graphPolynomial a).coeff k =
      (n.choose k : ℝ) * (OMA.S_arxiv_2401_14927.reducedLaplacian a).det := by
    intro k
    rw [hP, Polynomial.coeff_mul_C, Polynomial.coeff_one_add_X_pow]
  have hnorm : ∀ k, k ≤ n →
      OMA.S_arxiv_2401_14927.normalizedCoeff (OMA.S_arxiv_2401_14927.graphPolynomial a) n k =
        (OMA.S_arxiv_2401_14927.reducedLaplacian a).det := by
    intro k hk
    unfold OMA.S_arxiv_2401_14927.normalizedCoeff
    rw [hcoeff]
    have hne : (n.choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hk).ne'
    field_simp
  refine ⟨fun k _ => ?_, fun k hk0 hkn => ?_⟩
  · rw [hcoeff]
    exact mul_nonneg (Nat.cast_nonneg _) hd
  · rw [hnorm (k + 1) (by omega), hnorm (k - 1) (by omega), hnorm k (by omega)]
    exact le_of_eq (sq _).symm
