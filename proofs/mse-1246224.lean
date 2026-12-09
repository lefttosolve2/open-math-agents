import OMAStatements.S_mse_1246224
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1246224.main := by
  refine ⟨fun x => x, fun x => -x, by fun_prop, by fun_prop, ?_⟩
  intro h
  apply not_differentiableAt_abs_zero
  have habs : (fun x : ℝ => max x (-x)) = fun x => |x| := by
    funext x
    exact (abs_eq_max_neg).symm
  have h0 := h 0
  rw [habs] at h0
  exact h0
