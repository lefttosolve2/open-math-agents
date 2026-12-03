import OMAStatements.S_mo_301313
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301313.main := by
  intro n A hA k f g hf hg
  match k, f, g, hf, hg with
  | 0, f, g, _, _ => exact ⟨1, by simp⟩
  | 1, f, g, _, _ =>
    rw [Matrix.det_unique]
    have h0 : f 0 = 0 := Subsingleton.elim _ _
    have hd : (default : Fin 1) = 0 := rfl
    simp only [Matrix.submatrix_apply, hd, h0]
    rcases hA (g 0) with h | h | h
    · exact ⟨0, by rw [h]; simp⟩
    · exact ⟨1, by rw [h]; simp⟩
    · exact ⟨-1, by rw [h]; simp⟩
  | k + 2, f, g, hf, _ =>
    exfalso
    have := hf (Subsingleton.elim (f 0) (f 1))
    simp at this

