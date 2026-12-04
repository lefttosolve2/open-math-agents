import OMAStatements.S_arxiv_2401_14927

namespace OMA.X_arxiv_2401_14927
open OMA.S_arxiv_2401_14927 Polynomial

lemma symm {n : ℕ} (a : VertexPair n → ℕ) : (reducedLaplacian a).transpose = reducedLaplacian a := by
  unfold reducedLaplacian
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

lemma det_nonneg' {n : ℕ} (a : VertexPair n → ℕ) : 0 ≤ (reducedLaplacian a).det := by
  have hD : (Matrix.diagonal (fun e => (a e : ℝ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun e => by positivity)
  have := hD.mul_mul_conjTranspose_same (incidence n)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  exact this.det_nonneg

lemma poly_eq {n : ℕ} (a : VertexPair n → ℕ) :
    graphPolynomial a = (X + 1) ^ n * C (reducedLaplacian a).det := by
  unfold graphPolynomial
  simp only
  rw [← Matrix.transpose_map, symm, show ∀ M : Matrix (Fin n) (Fin n) ℝ[X], M + (X : ℝ[X]) • M =
    (X + 1 : ℝ[X]) • M from fun M => by rw [add_smul, one_smul, add_comm], Matrix.det_smul,
    Fintype.card_fin]
  congr 1
  exact (RingHom.map_det C _).symm

lemma coeff_eq {n : ℕ} (a : VertexPair n → ℕ) (k : ℕ) :
    (graphPolynomial a).coeff k = (n.choose k : ℝ) * (reducedLaplacian a).det := by
  rw [poly_eq, coeff_mul_C, coeff_X_add_one_pow]

lemma norm_eq {n : ℕ} (a : VertexPair n → ℕ) (k : ℕ) (hk : k ≤ n) :
    normalizedCoeff (graphPolynomial a) n k = (reducedLaplacian a).det := by
  unfold normalizedCoeff
  rw [coeff_eq]
  have : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  field_simp

end OMA.X_arxiv_2401_14927

open OMA.S_arxiv_2401_14927 OMA.X_arxiv_2401_14927 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_14927.main := by
  intro n a _
  refine ⟨fun k _ => ?_, fun k hk0 hkn => ?_⟩
  · rw [coeff_eq]; exact mul_nonneg (by positivity) (det_nonneg' a)
  · rw [norm_eq a (k + 1) (by omega), norm_eq a (k - 1) (by omega), norm_eq a k (by omega)]
    nlinarith
