import OMAStatements.S_arxiv_2401_14927

open OMA.S_arxiv_2401_14927

namespace OMA.P_arxiv_2401_14927

open Polynomial

lemma lap_symm {n : ℕ} (a : VertexPair n → ℕ) :
    (reducedLaplacian a).transpose = reducedLaplacian a := by
  unfold reducedLaplacian
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

lemma lap_det_nonneg {n : ℕ} (a : VertexPair n → ℕ) : 0 ≤ (reducedLaplacian a).det := by
  have h : (Matrix.diagonal (fun e : VertexPair n => (a e : ℝ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.2 (fun e => Nat.cast_nonneg _)
  have h2 := h.mul_mul_conjTranspose_same (incidence n)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h2
  exact h2.det_nonneg

lemma poly_eq {n : ℕ} (a : VertexPair n → ℕ) :
    graphPolynomial a = (1 + X) ^ n * C (reducedLaplacian a).det := by
  unfold graphPolynomial
  simp only
  have ht : ((reducedLaplacian a).map (C : ℝ →+* ℝ[X])).transpose =
      (reducedLaplacian a).map (C : ℝ →+* ℝ[X]) := by
    ext i j
    have h := congrFun (congrFun (lap_symm a) i) j
    simp only [Matrix.transpose_apply, Matrix.map_apply] at h ⊢
    rw [h]
  rw [ht]
  have h2 : (reducedLaplacian a).map (C : ℝ →+* ℝ[X]) +
      (X : ℝ[X]) • (reducedLaplacian a).map (C : ℝ →+* ℝ[X]) =
      (1 + X : ℝ[X]) • (reducedLaplacian a).map (C : ℝ →+* ℝ[X]) := by
    rw [add_smul, one_smul]
  rw [h2, Matrix.det_smul, Fintype.card_fin, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

end OMA.P_arxiv_2401_14927

open OMA.P_arxiv_2401_14927 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_14927.main := by
  intro n a _
  have hd := lap_det_nonneg a
  have hc : ∀ k, (graphPolynomial a).coeff k = (n.choose k : ℝ) * (reducedLaplacian a).det := by
    intro k
    rw [poly_eq, Polynomial.coeff_mul_C, Polynomial.coeff_one_add_X_pow]
  have hn : ∀ k, k ≤ n →
      normalizedCoeff (graphPolynomial a) n k = (reducedLaplacian a).det := by
    intro k hk
    unfold normalizedCoeff
    rw [hc]
    have h0 : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    field_simp
  refine ⟨fun k _ => by rw [hc]; positivity, fun k hk0 hkn => ?_⟩
  rw [hn _ (by omega), hn _ (by omega), hn _ (by omega)]
  exact le_of_eq (sq _).symm
