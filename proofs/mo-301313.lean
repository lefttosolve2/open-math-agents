import OMAStatements.S_mo_301313
import Mathlib

/-!
A square submatrix with injective row map from Fin k into Fin 1 has k at most 1. For k = 0 the
determinant is 1, for k = 1 it is an entry of A, which lies in 0, 1, -1 by hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301313.main := by
  intro n A hA k f g hf _
  match k, f, g, hf with
  | 0, f, g, _ => exact ⟨1, by simp⟩
  | 1, f, g, _ =>
    rw [Matrix.det_unique, Matrix.submatrix_apply, Subsingleton.elim (f default) 0]
    rcases hA (g 0) with h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  | k + 2, f, _, hf => exact absurd (hf (Subsingleton.elim (f 0) (f 1))) (by simp)
