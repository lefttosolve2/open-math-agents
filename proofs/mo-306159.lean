import OMAStatements.S_mo_306159

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306159.main) := by
  intro h
  let X : Fin 3 → ℝ := ![-1, 0, 1]
  let H : Fin 3 → ℝ := ![1, -2, 1]
  have hi : Function.Injective X := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [X] at *
  obtain ⟨A, B, e⟩ := h (Fin 3) (fun _ => 1/3) (by intro i; norm_num) (by norm_num [Fin.sum_univ_succ]) X (fun _ => 0) H hi (by norm_num [Fin.sum_univ_succ, X]) (by simp) (by norm_num [Fin.sum_univ_succ, H])
  have he := e 1
  norm_num [X, H] at he
