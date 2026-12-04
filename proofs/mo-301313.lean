import OMAStatements.S_mo_301313

theorem OMA.solution : type_of% @OMA.S_mo_301313.main := by
  intro n A hA k f g hf _
  match k, f, hf with
  | 0, f, _ => exact ⟨1, by simp⟩
  | 1, f, _ =>
    rw [Matrix.det_unique, Matrix.submatrix_apply, Subsingleton.elim (f default) 0]
    rcases hA (g 0) with h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  | k + 2, f, hf =>
    exact absurd (hf (Subsingleton.elim (f 0) (f 1))) (by simp)
