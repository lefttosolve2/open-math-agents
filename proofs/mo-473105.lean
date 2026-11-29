import OMAStatements.S_mo_473105

/-!
# Counterexample to a diagonal correlation inequality for matrix powers

We disprove the universal inequality
`(1 / N) * ∑ i, (A ^ 1) i i * (A ^ 3) i i ≥ ((1 / N) * ∑ i, (A ^ 1) i i) * ((1 / N) * ∑ i, (A ^ 3) i i)`
for real symmetric `N × N` matrices `A` by exhibiting the `3 × 3` symmetric matrix
`A = [[-2, 0, -2], [0, -2, -2], [-2, -2, -1]]`, where the left-hand side equals `145 / 3`
and the right-hand side equals `445 / 9`.
-/

private def counterexampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-2, 0, -2], ![0, -2, -2], ![-2, -2, -1]]

private def counterexampleA2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![8, 4, 6], ![4, 8, 6], ![6, 6, 9]]

private def counterexampleA3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-28, -20, -30], ![-20, -28, -30], ![-30, -30, -33]]

theorem OMA.solution : type_of% @OMA.S_mo_473105.main := by
  intro h
  have hsymm : counterexampleA.transpose = counterexampleA := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hA2 : counterexampleA * counterexampleA = counterexampleA2 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [counterexampleA, counterexampleA2] <;> norm_num
  have hA3 : counterexampleA ^ 3 = counterexampleA3 := by
    change counterexampleA ^ (2 + 1) = counterexampleA3
    rw [pow_succ, sq, hA2]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [counterexampleA, counterexampleA2, counterexampleA3] <;> norm_num
  have hA := h 3 counterexampleA hsymm
  rw [pow_one, hA3] at hA
  simp only [Fin.sum_univ_three, counterexampleA, counterexampleA3,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA
  norm_num at hA
