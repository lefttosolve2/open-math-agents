import OMAStatements.S_mo_412635
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_412635.main := by
  refine ⟨fun x y => ⟨fun t => x + (y - x) * t, by simp, by simp, fun t => ?_⟩, ?_⟩
  · simpa using ((hasDerivAt_id t).const_mul (y - x)).const_add x
  · intro ρ h x
    have hd : Differentiable ℝ (fun s => ρ s x) := fun t => (h x t).differentiableAt
    exact is_const_of_deriv_eq_zero hd (fun t => (h x t).deriv) 1 0

