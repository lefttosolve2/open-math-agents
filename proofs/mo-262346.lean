import OMAStatements.S_mo_262346
import Mathlib

/-!
# MO 262346: the block correlation matrix

Let `B : p × q` be the 0/1 block-membership matrix (`B i a = 1` iff `block i = a`). Then
`R = 1.submatrix block block = B * Bᴴ`. Hence `R` is positive semidefinite and
`rank R ≤ rank B ≤ q`. The diagonal and off-block entries come straight from `1`.
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_262346.main := by
  intro p q block
  dsimp only
  set B : Matrix (Fin p) (Fin q) ℝ := (1 : Matrix (Fin q) (Fin q) ℝ).submatrix block id with hB
  have hR : (1 : Matrix (Fin q) (Fin q) ℝ).submatrix block block = B * Bᴴ := by
    rw [hB, conjTranspose_submatrix, conjTranspose_one,
      ← submatrix_mul (1 : Matrix (Fin q) (Fin q) ℝ) 1 block id block Function.bijective_id,
      Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hR]; exact posSemidef_self_mul_conjTranspose B
  · rw [hR]; exact (rank_mul_le_left _ _).trans (rank_le_width B)
  · intro i; simp
  · intro i j h; simp [one_apply_ne h]
