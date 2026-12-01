import OMAStatements.S_mo_306159

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306159.main) := by
  intro h
  have hX : Function.Injective (![-1, 0, 1] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij
  obtain ⟨A, B, hAB⟩ := h (Fin 3) (fun _ => 1 / 3) (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_three]) ![-1, 0, 1] (fun _ => 0) ![1, -2, 1] hX
    (by norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]) (by simp) (by norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])
  have := hAB 1
  simp at this
