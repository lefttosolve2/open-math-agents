import OMAStatements.S_mo_262346
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262346.main := by
  classical
  intro p q block
  dsimp
  constructor
  · exact Matrix.PosSemidef.submatrix (Matrix.PosSemidef.one) block
  · constructor
    · have h := Matrix.rank_submatrix_le (1 : Matrix (Fin q) (Fin q) ℝ) block block
      simpa using h
    · constructor
      · intro i
        exact Matrix.one_apply_eq _
      · intro i j hij
        exact Matrix.one_apply_ne hij
