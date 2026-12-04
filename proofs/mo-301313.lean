import OMAStatements.S_mo_301313
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301313.main := by
  intro n A hA k f g hf hg
  match k, f, g, hf, hg with
  | 0, f, g, _, _ => exact ⟨1, by simp⟩
  | 1, f, g, _, _ =>
    have h0 : f 0 = 0 := Subsingleton.elim _ _
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, h0]
    rcases hA (g 0) with h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  | k + 2, f, g, hf, _ =>
    exfalso
    have h := hf (Subsingleton.elim (f 0) (f 1))
    simp [Fin.ext_iff] at h
