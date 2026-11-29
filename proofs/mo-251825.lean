import OMAStatements.S_mo_251825

open Matrix OMA.S_mo_251825

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251825.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i = 0 then 1 else 0
  have hh := (h 2 1 (by decide) A (by ext i j; fin_cases i; fin_cases j; simp [mul_apply, Fin.sum_univ_two]; simp [A]) (fun _ => 1) (by norm_num) 2 1 (by norm_num) (by norm_num)).diag_pos (i := 0)
  simp [T, mul_apply, diagonal_apply] at hh
  norm_num [A] at hh
