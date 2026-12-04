import OMAStatements.S_mo_301313
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301313.main := by
  intro n A h
  rw [Matrix.isTotallyUnimodular_iff]
  intro k f g
  rcases k with _ | _ | k
  · exact ⟨1, by simp⟩
  · rw [Matrix.det_fin_one, Matrix.submatrix_apply]
    have hf : f 0 = 0 := Subsingleton.elim _ _
    rw [hf]
    rcases h (g 0) with h0 | h0 | h0 <;> rw [h0]
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩
  · refine ⟨0, ?_⟩
    rw [Matrix.det_zero_of_row_eq (i := (0 : Fin (k+2))) (j := 1) (by simp)]
    · rfl
    · funext c
      simp only [Matrix.submatrix_apply]
      rw [Subsingleton.elim (f 0) (f 1)]
