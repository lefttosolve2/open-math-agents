import OMAStatements.S_mse_3197806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3197806.main := by
  intro G _ H
  refine ⟨{ carrier := {x : G | x ^ 2 ∈ H}, mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ }, rfl⟩
  · intro a b ha hb
    show (a * b) ^ 2 ∈ H
    rw [mul_pow]
    exact H.mul_mem ha hb
  · show (1 : G) ^ 2 ∈ H
    rw [one_pow]
    exact H.one_mem
  · intro a ha
    show a⁻¹ ^ 2 ∈ H
    rw [inv_pow]
    exact H.inv_mem ha
