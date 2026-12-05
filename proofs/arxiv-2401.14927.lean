import OMAStatements.S_arxiv_2401_14927

open Polynomial OMA.S_arxiv_2401_14927

lemma OMA.pairedArcLaplacian_posSemidef {n : ℕ} (a : VertexPair n → ℕ) :
    (reducedLaplacian a).PosSemidef := by
  have h : (Matrix.diagonal fun e => (a e : ℝ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun e => Nat.cast_nonneg (a e)
  simpa only [reducedLaplacian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    h.mul_mul_conjTranspose_same (incidence n)

lemma OMA.pairedArcPolynomial_coeff {n : ℕ} (a : VertexPair n → ℕ) (k : ℕ) :
    (graphPolynomial a).coeff k = (reducedLaplacian a).det * (n.choose k : ℝ) := by
  have hs : (reducedLaplacian a).transpose = reducedLaplacian a := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (OMA.pairedArcLaplacian_posSemidef a).isHermitian.eq
  let L : Matrix (Fin n) (Fin n) ℝ[X] := (reducedLaplacian a).map C
  have ht : L.transpose = L :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.map C) hs
  have hadd : L + (X : ℝ[X]) • L = (1 + X : ℝ[X]) • L := by
    rw [add_smul, one_smul]
  have hdet : L.det = C (reducedLaplacian a).det :=
    (RingHom.map_det (C : ℝ →+* ℝ[X]) (reducedLaplacian a)).symm
  have hp : graphPolynomial a = C (reducedLaplacian a).det * (1 + X) ^ n := by
    change (L + X • L.transpose).det = _
    rw [ht, hadd, Matrix.det_smul, Fintype.card_fin, hdet, mul_comm]
  rw [hp, coeff_C_mul, coeff_one_add_X_pow]

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_14927.main := by
  intro n a _
  have hn := (OMA.pairedArcLaplacian_posSemidef a).det_nonneg
  have hnorm (k : ℕ) (hk : k ≤ n) :
      normalizedCoeff (graphPolynomial a) n k = (reducedLaplacian a).det := by
    unfold normalizedCoeff
    rw [OMA.pairedArcPolynomial_coeff, mul_div_cancel_right₀]
    exact_mod_cast (Nat.choose_pos hk).ne'
  constructor
  · intro k _
    rw [OMA.pairedArcPolynomial_coeff]
    exact mul_nonneg hn (Nat.cast_nonneg _)
  · intro k _ hk
    rw [hnorm (k + 1) hk, hnorm (k - 1) ((Nat.sub_le _ _).trans hk.le),
      hnorm k hk.le, pow_two]

