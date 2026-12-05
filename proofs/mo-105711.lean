import OMAStatements.S_mo_105711
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_105711.main := by
  intro K _ n
  refine ⟨Matrix.det, ⟨?_, ?_⟩, ?_⟩
  · intro d
    exact Matrix.det_diagonal
  · intro t A
    simp [Matrix.det_mul, Matrix.TransvectionStruct.det]
  · rintro G ⟨hG1, hG2⟩
    have hL : ∀ (L : List (Matrix.TransvectionStruct (Fin n) K))
        (B : Matrix (Fin n) (Fin n) K),
        G ((L.map Matrix.TransvectionStruct.toMatrix).prod * B) = G B := by
      intro L
      induction L with
      | nil => intro B; simp
      | cons t L ih =>
        intro B
        rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, (hG2 t _).1, ih]
    have hR : ∀ (L : List (Matrix.TransvectionStruct (Fin n) K))
        (B : Matrix (Fin n) (Fin n) K),
        G (B * (L.map Matrix.TransvectionStruct.toMatrix).prod) = G B := by
      intro L
      induction L with
      | nil => intro B; simp
      | cons t L ih =>
        intro B
        rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, ih, (hG2 t _).2]
    funext M
    obtain ⟨L, L', D, h⟩ :=
      Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
    rw [h, hR, hL, hG1]
    simp [Matrix.det_mul, Matrix.TransvectionStruct.det_toMatrix_prod]
