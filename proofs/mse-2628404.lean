import OMAStatements.S_mse_2628404
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2628404.main := by
  intro n p q
  refine Function.Involutive.bijective (fun σ => ?_)
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [Equiv.swap_comm, ← mul_assoc, Equiv.swap_mul_self, one_mul]
