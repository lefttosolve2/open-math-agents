import OMAStatements.S_mo_379382

-- Problem: mo-379382
-- Upstream: formal-conjectures statements/mo-379382.lean (declaration OMA.S_mo_379382.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. b^2 - 4ac = (2ar + b)^2 - 4a(ar^2 + br + c); conversely r = -b/(2a).
-/

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := by
  intro a b c ha
  have k : 2 * a * (2 * a)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero ha)
  constructor
  · rintro ⟨r, h1, h2⟩
    linear_combination (2 * a * r + b) * h2 - 4 * a * h1
  · intro h
    refine ⟨-b * (2 * a)⁻¹, ?_, ?_⟩
    · linear_combination (a * ((2 * a)⁻¹) ^ 2 - (2 * a)⁻¹) * h + c * (2 * a * (2 * a)⁻¹ - 1) * k
    · linear_combination (-b) * k
