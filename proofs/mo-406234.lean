import OMAStatements.S_mo_406234

open OMA.S_mo_406234

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406234.main) := by
  intro claim
  let X : Matrix (Fin 16) (Fin 2) ℝ :=
    fun i => ![4/5, if i.val < 8 then 3/5 else -(3/5)]
  let v : Fin 2 → ℝ := ![256/25, 144/25]
  have b : ∀ i, ∑ j, (X i j)^2 = 1 := by
    intro i
    by_cases hi : i.val < 8 <;> norm_num [X, Fin.sum_univ_two, hi]
  have d : X.transpose * X = diagonal v := by
    ext i j
    change (∑ k, X k i * X k j) = diagonal v i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal, X, v, Fin.sum_univ_succ]
  have c : Antitone v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [v] at *
  have a := claim 16 1 X 1 v b (by simp) (by simpa using d) c
    (by norm_num [v, Fin.last])
  have e : perpCount X 1 = 0 := by
    classical
    simp [perpCount, Matrix.one_apply, X]
  rw [e] at a
  norm_num at a
