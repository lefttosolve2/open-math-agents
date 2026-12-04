import OMAStatements.S_mo_279520
import Mathlib

open Polynomial OMA.S_mo_279520

theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  have h₁ : derivative P₁ = 1 := by simp [P₁]
  have h₂ : derivative P₂ = 2 * X - 6 := by
    norm_num [P₂, derivative_pow, derivative_mul] <;> ring
  have h₃ : derivative P₃ = 6 * X ^ 2 - 42 * X + 84 := by
    norm_num [P₃, derivative_pow, derivative_mul] <;> ring
  have h₄ : derivative P₄ = 24 * X ^ 3 - 276 * X ^ 2 + 1176 * X - 1908 := by
    norm_num [P₄, derivative_pow, derivative_mul] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h₂, h₁, P₁]
    ring
  · rw [h₃, h₂, P₂]
    ring
  · rw [h₄, h₃, P₃]
    ring
  · intro h
    have he := congrArg (eval (0 : ℤ)) h
    norm_num [h₂, h₁, P₁] at he
