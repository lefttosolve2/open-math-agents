import OMAStatements.S_mo_473105

namespace OMA_mo_473105_Proof

private def witness : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => -2
    | 0, 2 => -2
    | 1, 1 => -2
    | 1, 2 => -2
    | 2, 0 => -2
    | 2, 1 => -2
    | 2, 2 => -1
    | _, _ => 0

private lemma witness_symm : witness.transpose = witness := by
  ext i j
  rw [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [witness]

private lemma witness_lt :
    (1 / (3 : ℝ)) * (∑ i, (witness ^ 1) i i * (witness ^ 3) i i) <
      ((1 / (3 : ℝ)) * ∑ i, (witness ^ 1) i i) *
        ((1 / (3 : ℝ)) * ∑ i, (witness ^ 3) i i) := by
  have h1 : witness ^ 1 = witness := pow_one witness
  have h3 : witness ^ 3 = witness * witness * witness := by
    rw [pow_succ, pow_succ, pow_one]
  rw [h1, h3]
  simp only [Fin.sum_univ_three, Matrix.mul_apply, witness, Matrix.of_apply]
  norm_num

end OMA_mo_473105_Proof

theorem OMA.solution : type_of% @OMA.S_mo_473105.main := by
  intro h
  have hle := h 3 OMA_mo_473105_Proof.witness OMA_mo_473105_Proof.witness_symm
  exact absurd hle (not_le_of_gt OMA_mo_473105_Proof.witness_lt)
