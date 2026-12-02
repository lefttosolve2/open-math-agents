import OMAStatements.S_mo_262346
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262346.main := by
  intro p q block
  let I : Matrix (Fin q) (Fin q) ℝ := 1
  refine ⟨(show I.PosSemidef from Matrix.PosSemidef.one).submatrix block, ?_, ?_, ?_⟩
  · exact (Matrix.rank_submatrix_le I block block).trans
      (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width I)
  · intro i
    change I (block i) (block i) = 1
    simp [I]
  · intro i j hij
    change I (block i) (block j) = 0
    simp [I, Matrix.one_apply, hij]
