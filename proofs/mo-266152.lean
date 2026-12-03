import OMAStatements.S_mo_266152

-- Problem: The angles subtended in a TSP tour
-- Upstream: formal-conjectures statements/mo-266152.lean:0 (declaration OMA.S_mo_266152.main)
-- Credit: @SecretMNC (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-- Each leg-substitution in a TSP tour shortcut is strict: for positive legs `a`, `b`,
the detour `2a + 2b` is shorter than replacing either leg by the hypotenuse
`√(a² + b²)`, since each leg is strictly shorter than the hypotenuse. -/
theorem OMA.solution : type_of% @OMA.S_mo_266152.main := by
  intro a b ha hb
  have h1 : b < Real.sqrt (a ^ 2 + b ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have h2 : a < Real.sqrt (a ^ 2 + b ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  exact ⟨by nlinarith, by nlinarith⟩
