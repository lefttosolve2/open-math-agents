import OMAStatements.S_mo_412635
import Mathlib

open OMA.S_mo_412635


theorem OMA.solution : type_of% @OMA.S_mo_412635.main := by
  refine ⟨fun x y => ⟨fun t => x + t * (y - x), by simp, by ring, fun t => ?_⟩, fun ρ h x => ?_⟩
  · simpa using ((hasDerivAt_id t).mul_const (y - x)).const_add x
  · have hd : Differentiable ℝ (fun s => ρ s x) := fun t => (h x t).differentiableAt
    exact is_const_of_deriv_eq_zero hd (fun t => (h x t).deriv) 1 0
