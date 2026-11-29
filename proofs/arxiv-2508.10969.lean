import OMAStatements.S_arxiv_2508_10969

open OMA.S_arxiv_2508_10969

private def oneBox (a : Fin 2) : Tableau 2 where
  rows := 1
  cols := 1
  rows_pos := by decide
  cols_pos := by decide
  entry := fun _ => a

private theorem oneBox_increasing (a : Fin 2) : (oneBox a).Increasing := by
  change (∀ _ : Fin 1, StrictMono (fun _ : Fin 1 => a)) ∧
    (∀ _ : Fin 1, StrictMono (fun _ : Fin 1 => a))
  constructor <;> intro _ i j h
  all_goals
    have hij : i = j := Subsingleton.elim _ _
    exact (lt_irrefl _ (hij ▸ h)).elim

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_10969.main) := by
  intro h
  have hEq := h 2 (oneBox 0) (oneBox 1) (oneBox_increasing 0) (oneBox_increasing 1) rfl
  have hLabel := congrArg (fun T : Tableau 2 =>
    T.entry (⟨0, T.rows_pos⟩, ⟨0, T.cols_pos⟩)) hEq
  exact (by decide : (0 : Fin 2) ≠ 1) hLabel
