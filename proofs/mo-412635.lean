import OMAStatements.S_mo_412635
import Mathlib

-- Problem: mo-412635, straight-line paths have constant velocity; zero time-derivative means constant in time
-- Upstream: formal-conjectures statements/mo-412635.lean:0 (declaration OMA.S_mo_412635.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_412635.main := by
  refine ⟨fun x y => ⟨fun t => x + (y - x) * t, by simp, by simp, fun t => ?_⟩, fun ρ h x => ?_⟩
  · have h1 := ((hasDerivAt_id t).const_mul (y - x)).const_add x
    simpa using h1
  · have hd : Differentiable ℝ (fun s => ρ s x) := fun t => (h x t).differentiableAt
    exact is_const_of_deriv_eq_zero hd (fun t => (h x t).deriv) 1 0
