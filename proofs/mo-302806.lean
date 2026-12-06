import OMAStatements.S_mo_302806

open OMA.S_mo_302806

/-- Proof that Lorentz boosts in `(1, 1)` signature preserve `x² - y²` and compose additively
in the hyperbolic angle parameter. -/
theorem OMA.solution : type_of% @OMA.S_mo_302806.main := by
  intro t s x y
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (x ^ 2 - y ^ 2) * Real.cosh_sq_sub_sinh_sq t
  · rw [Real.cosh_add, Real.sinh_add]
    ring
  · rw [Real.sinh_add, Real.cosh_add]
    ring
