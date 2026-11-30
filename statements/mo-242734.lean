import Mathlib

/-!
Claim: for all `α β ∈ (-1, 1)`, the function
`f α β = ∫_0^∞ x^α / (1 + 2 x cos(π β) + x^2) dx`
is symmetric, i.e. `f α β = f β α`.
Source: https://mathoverflow.stackexchange.com/questions/242734
-/
-- Credit: @max-otc

namespace OMA.S_mo_242734

noncomputable def f (α β : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    x ^ α / (1 + 2 * x * Real.cos (Real.pi * β) + x ^ 2)

theorem main :
    ∀ α β : ℝ, α ∈ Set.Ioo (-1) 1 → β ∈ Set.Ioo (-1) 1 →
      f α β = f β α := by
  sorry

end OMA.S_mo_242734
