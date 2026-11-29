import OMAStatements.S_mo_299756

open OMA.S_mo_299756

theorem OMA.solution : type_of% @OMA.S_mo_299756.main := by
  intro R _ m
  constructor
  · rintro ⟨x, hx⟩
    let X : Matrix (Fin 2) (Fin 2) R := !![x, 0; 0, 1]
    refine ⟨X, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, diagMap, Matrix.mul_apply, Fin.sum_univ_two, hx]
  · rintro ⟨X, hX⟩
    refine ⟨X.det, ?_⟩
    simpa [Matrix.det_mul, Matrix.det_fin_two, diagMap] using congrArg Matrix.det hX