import OMAStatements.S_mo_246932

/-!
# Characteristic polynomial of a block-scaled Laplacian matrix

We prove the Sylvester characteristic polynomial identity for rectangular matrices
over a commutative ring via a block-matrix determinant factorization over the
polynomial ring, and apply it to the factorization `blockMatrix L e = U * V`
where `V * U = L * Matrix.diagonal (fun j => ∑ k, e j k ^ 2)`.
-/

open OMA.S_mo_246932

private lemma charpoly_mul_comm_rect {R : Type*} [CommRing R]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β R) (B : Matrix β α R) :
    Polynomial.X ^ Fintype.card β * (A * B).charpoly =
      Polynomial.X ^ Fintype.card α * (B * A).charpoly := by
  let A' : Matrix α β (Polynomial R) := A.map Polynomial.C
  let B' : Matrix β α (Polynomial R) := B.map Polynomial.C
  have hAB : (A * B).map Polynomial.C = A' * B' := by
    ext i j
    simp [A', B', Matrix.mul_apply, map_sum, map_mul]
  have hBA : (B * A).map Polynomial.C = B' * A' := by
    ext i j
    simp [A', B', Matrix.mul_apply, map_sum, map_mul]
  have hmul :
      Matrix.fromBlocks (Matrix.charmatrix (A * B)) (-A') 0
          (Matrix.scalar β Polynomial.X) *
        Matrix.fromBlocks (1 : Matrix α α (Polynomial R)) 0 (-B')
          (1 : Matrix β β (Polynomial R)) =
      Matrix.fromBlocks (1 : Matrix α α (Polynomial R)) 0 (-B')
          (1 : Matrix β β (Polynomial R)) *
        Matrix.fromBlocks (Matrix.scalar α Polynomial.X) (-A') 0
          (Matrix.charmatrix (B * A)) := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    · simp [Matrix.charmatrix, hAB]
    · simp
    · ext i j
      simp [Matrix.scalar_apply, mul_comm]
    · simp [Matrix.charmatrix, hBA]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fromBlocks_zero₂₁] at hdet
  simp only [Matrix.det_one, mul_one, one_mul, Matrix.scalar_apply,
    Matrix.det_diagonal, Finset.prod_const, Finset.card_univ] at hdet
  simpa [Matrix.charpoly, mul_comm] using hdet

private def liftLeft {n : ℕ} {d : Fin n → ℕ} (e : (i : Fin n) → Fin (d i) → ℝ) :
    Matrix (Coordinates d) (Fin n) ℝ :=
  fun u k => if u.1 = k then e u.1 u.2 else 0

private def liftRight {n : ℕ} {d : Fin n → ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (e : (i : Fin n) → Fin (d i) → ℝ) :
    Matrix (Fin n) (Coordinates d) ℝ :=
  fun k v => L k v.1 * e v.1 v.2

private lemma liftLeft_mul_liftRight {n : ℕ} {d : Fin n → ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (e : (i : Fin n) → Fin (d i) → ℝ) :
    liftLeft e * liftRight L e = blockMatrix L e := by
  ext u v
  simp [liftLeft, liftRight, blockMatrix, Matrix.mul_apply]
  ring

private lemma liftRight_mul_liftLeft {n : ℕ} {d : Fin n → ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (e : (i : Fin n) → Fin (d i) → ℝ) :
    liftRight L e * liftLeft e = L * Matrix.diagonal (fun j => ∑ k, e j k ^ 2) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_diagonal, Fintype.sum_sigma]
  simp only [liftRight, liftLeft, mul_ite, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp [Finset.mul_sum, sq, mul_assoc]
  · intro b _ hbj
    simp [hbj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem OMA.solution : type_of% @OMA.S_mo_246932.main := by
  intro n d L e _ _ _
  have h := charpoly_mul_comm_rect (liftLeft e) (liftRight L e)
  rw [liftLeft_mul_liftRight, liftRight_mul_liftLeft] at h
  simpa [Coordinates, Fintype.card_sigma, Fintype.card_fin] using h
