import OMAStatements.S_mo_262346
import Mathlib

-- R is a principal-type submatrix of the identity: PSD, factors through q columns.
theorem OMA.solution : type_of% @OMA.S_mo_262346.main := by
  intro p q block
  refine ⟨Matrix.PosSemidef.one.submatrix block, ?_, ?_, ?_⟩
  · have e : (1 : Matrix (Fin q) (Fin q) ℝ).submatrix block block
        = (1 : Matrix (Fin q) (Fin q) ℝ).submatrix block id
          * (1 : Matrix (Fin q) (Fin q) ℝ).submatrix id block := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    show ((1 : Matrix (Fin q) (Fin q) ℝ).submatrix block block).rank ≤ q
    rw [e]
    refine (Matrix.rank_mul_le_left _ _).trans ?_
    simpa using Matrix.rank_le_width ((1 : Matrix (Fin q) (Fin q) ℝ).submatrix block id)
  · intro i
    simp
  · intro i j h
    simp [Matrix.one_apply, h]
