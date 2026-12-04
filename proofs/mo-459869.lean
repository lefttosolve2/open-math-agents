import OMAStatements.S_mo_459869
import Mathlib

-- Problem: mo-459869, u/(u+v) <= 1/4 iff u <= v/3, and the integral of v/3 over [0,1] is 1/6, not 1/4
-- Upstream: formal-conjectures statements/mo-459869.lean:0 (declaration OMA.S_mo_459869.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_459869.main := by
  refine ⟨fun u v _ _ huv => ?_, ?_, by norm_num⟩
  · rw [div_le_iff₀ huv]
    constructor <;> intro h <;> linarith
  · rw [intervalIntegral.integral_div, integral_id]
    norm_num
