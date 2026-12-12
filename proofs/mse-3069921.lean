import OMAStatements.S_mse_3069921
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3069921.main := by
  constructor
  · intro G _ x y z h
    have h1 : y * z = x⁻¹ := by
      rw [mul_assoc] at h
      exact eq_inv_of_mul_eq_one_right h
    rw [h1, inv_mul_cancel]
  · intro h
    have key := h (Equiv.Perm (Fin 3)) (Equiv.swap 0 1) (Equiv.swap 1 2)
      (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ (mul_inv_cancel _)
    rw [mul_inv_eq_one] at key
    have e2 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) key
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at e2
