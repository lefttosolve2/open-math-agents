import OMAStatements.S_mo_371274
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B h
  have hp : ((X+W) * B * (X+W).transpose) * (X+W) = X+W := by
    calc
      ((X+W) * B * (X+W).transpose) * (X+W) =
          (X+W) * (B * ((X+W).transpose * (X+W))) := by simp only [Matrix.mul_assoc]
      _ = X+W := by rw [h]; simp
  rw [Matrix.mul_add] at hp
  exact eq_sub_of_add_eq hp