import OMAStatements.S_mo_246932


open OMA.S_mo_246932

theorem OMA.solution : type_of% @OMA.S_mo_246932.main := by
  intro n d L e _ _ _
  let A : Matrix (Coordinates d) (Fin n) ℝ := Matrix.of fun u j => if u.1 = j then e u.1 u.2 else 0
  let B : Matrix (Fin n) (Coordinates d) ℝ := Matrix.of fun i v => L i v.1 * e v.1 v.2
  have hAB : A * B = blockMatrix L e := by
    ext u v
    rw [Matrix.mul_apply]
    simp [A, B, blockMatrix, mul_left_comm, mul_assoc]
  have hBA : B * A = L * Matrix.diagonal (fun j => ∑ k, e j k ^ 2) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.mul_diagonal]
    simp [A, B,
      mul_ite, Finset.mul_sum, pow_two, mul_assoc]
  simpa [Coordinates, Fintype.card_sigma, hAB, hBA] using Matrix.charpoly_mul_comm' A B
