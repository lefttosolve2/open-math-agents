import OMAStatements.S_mo_301313
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301313.main := by
  intro n A hA
  intro k f g hf hg
  match k, f, g, hf, hg with
  | 0, f, g, _, _ => exact ⟨1, by simp⟩
  | 1, f, g, _, _ =>
    rw [Matrix.det_unique]
    have hf0 : f default = 0 := Subsingleton.elim _ _
    simp only [Matrix.submatrix_apply, hf0]
    rcases hA (g 0) with h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  | k + 2, f, g, hf, _ =>
    exfalso
    have : f 0 = f 1 := Subsingleton.elim _ _
    exact absurd (hf this) (by simp)
