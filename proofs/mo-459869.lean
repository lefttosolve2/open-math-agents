import OMAStatements.S_mo_459869

-- Problem: mo-459869
-- Upstream: formal-conjectures statements/mo-459869.lean (declaration OMA.S_mo_459869.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Clear the denominator; integral of v/3 over [0,1] is 1/6.
-/

theorem OMA.solution : type_of% @OMA.S_mo_459869.main := by
  refine ⟨fun u v hu hv huv => ?_, ?_, by norm_num⟩
  · rw [div_le_iff₀ huv]
    constructor <;> intro h <;> linarith
  · rw [intervalIntegral.integral_div, integral_id]
    norm_num
