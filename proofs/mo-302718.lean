import OMAStatements.S_mo_302718
import Mathlib.Tactic

-- Problem: block identity for A X and X Aᵀ (MathOverflow 302718)
-- Credit: @yhay81
-- Multiply the blocks: [[0,I],[A,0]] [[0,X],[X,0]] = [[X,0],[0,AX]], then by [[0,Aᵀ],[I,0]].

theorem OMA.solution : type_of% @OMA.S_mo_302718.main := by
  intro R _ n A X
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp
