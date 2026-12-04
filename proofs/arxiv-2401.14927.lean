import OMAStatements.S_arxiv_2401_14927
import Mathlib

open OMA.S_arxiv_2401_14927 Polynomial Matrix

private lemma ps {n : ℕ} (a : VertexPair n → ℕ) : (reducedLaplacian a).PosSemidef := by
  have h := Matrix.PosSemidef.diagonal (d := fun e : VertexPair n => (a e : ℝ)) (by intro i; positivity)
  simpa [reducedLaplacian, Matrix.conjTranspose_eq_transpose_of_trivial] using h.mul_mul_conjTranspose_same (incidence n)

private lemma cf {n : ℕ} (a : VertexPair n → ℕ) (k : ℕ) : (graphPolynomial a).coeff k = (n.choose k : ℝ) * (reducedLaplacian a).det := by
  let L := (reducedLaplacian a).map (C : ℝ →+* ℝ[X])
  have hs : (reducedLaplacian a).transpose = reducedLaplacian a := by
    simp [reducedLaplacian, Matrix.transpose_mul, Matrix.mul_assoc]
  have ht : L.transpose = L := by simpa [L, Matrix.transpose_map] using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.map (C : ℝ →+* ℝ[X])) hs
  change ((L + X • L.transpose).det).coeff k = _
  rw [ht, show L + X • L = (1 + X : ℝ[X]) • L by rw [add_smul, one_smul]]
  have hd : L.det = C (reducedLaplacian a).det := (RingHom.map_det C (reducedLaplacian a)).symm
  rw [Matrix.det_smul, hd]
  simp [Polynomial.coeff_mul_C, Polynomial.coeff_one_add_X_pow]

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_14927.main := by
  intro n a _
  constructor
  · intro k _
    rw [cf]
    exact mul_nonneg (by positivity) (ps a).det_nonneg
  · intro k hk hn
    have h (j : ℕ) (hj : j ≤ n) : normalizedCoeff (graphPolynomial a) n j = (reducedLaplacian a).det := by
      have hp : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
      unfold normalizedCoeff
      rw [cf]
      field_simp
    rw [h _ (by omega), h _ (by omega), h _ (by omega), pow_two]
