import Mathlib

/-!
Claim: for the hitting-time generating function
`G(s) = (1 - √(1 - 4 p q s²)) / (2 q s)`, the other root of the quadratic,
`(1 + √(1 - 4 p q s²)) / (2 q s)`, equals `1 / (q s) - G(s)`.
Source: https://mathoverflow.net/questions/107981
-- Credit: @max-otc
-/

namespace OMA.S_mo_107981

/-- The root `G(s) = (1 - √(1 - 4pqs²)) / (2qs)`. -/
noncomputable def G (p q s : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * p * q * s ^ 2)) / (2 * q * s)

theorem main : ∀ p q s : ℝ,
    (1 + Real.sqrt (1 - 4 * p * q * s ^ 2)) / (2 * q * s) =
      1 / (q * s) - G p q s := by
  sorry

end OMA.S_mo_107981
