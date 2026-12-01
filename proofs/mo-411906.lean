import OMAStatements.S_mo_411906
open OMA.S_mo_411906
theorem OMA.solution : type_of% @OMA.S_mo_411906.main := by
  intro he
  let D : Matrix (Fin 1) (Fin 1) ℂ := 1
  let A : Matrix (Fin 2) (Fin 3) ℂ := D.submatrix (fun _ => 0) (fun _ => 0)
  have hd : D.rank = 1 := by simp [D, Matrix.rank_one]
  have hr : A.rank ≤ 1 := hd ▸ D.rank_submatrix_le (fun _ : Fin 2 => 0) (fun _ : Fin 3 => 0)
  have hback : A.submatrix (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0) = D := by ext i j; fin_cases i; fin_cases j; rfl
  have hl := A.rank_submatrix_le (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)
  rw [hback, hd] at hl
  have hc : A ∈ cone := ⟨A, 1, le_antisymm hr hl, (one_smul ℂ A).symm⟩
  rw [← he] at hc
  norm_num [proposed, A, D, Matrix.submatrix_apply] at hc
