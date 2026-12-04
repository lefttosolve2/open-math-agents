import OMAStatements.S_mo_355340
import Mathlib

-- Problem: mo-355340, a real square matrix is invertible iff 0 is not an eigenvalue
-- Upstream: formal-conjectures statements/mo-355340.lean:0 (declaration OMA.S_mo_355340.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_355340.main := by
  intro n A
  have e : (⇑(Matrix.toLin' A) : (Fin n → ℝ) → (Fin n → ℝ)) = A.mulVec :=
    funext fun v => Matrix.toLin'_apply A v
  rw [Module.End.hasEigenvalue_iff, not_not, Module.End.eigenspace_zero, LinearMap.ker_eq_bot, e]
  exact Matrix.mulVec_injective_iff_isUnit
