import OMAStatements.S_mo_416719
import Mathlib.Tactic

-- Problem: row orthogonality of a q-character table of S₄ (MathOverflow 416719)
-- Credit: @yhay81
-- Direct computation: each of the ten pairs of rows gives a polynomial identity in q.

open OMA.S_mo_416719 in
theorem OMA.solution : type_of% @OMA.S_mo_416719.main := by
  intro R _ q i j h
  fin_cases i <;> fin_cases j <;> simp [T, a, Fin.sum_univ_five] at h ⊢ <;> ring
