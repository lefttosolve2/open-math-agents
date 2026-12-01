import Mathlib

/-!
# Littlewood's conjecture on simultaneous Diophantine approximation

Source: https://en.wikipedia.org/wiki/Littlewood%27s_conjecture · posed by J. E. Littlewood (c. 1930);
discussed on MathOverflow (mo-393198).

Conjecture: for all real `α, β` and every `ε > 0` there is `n ≥ 1` with
`‖nα‖ · ‖nβ‖ < ε`, where `‖x‖` is the distance from `x` to the nearest integer.

Credit: @jazspid
-/

namespace OMA.S_mo_393198

/-- Distance from a real number to the nearest integer. -/
noncomputable def distToInt (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

/-- Littlewood's conjecture. -/
theorem main :
    ∀ α β : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, 0 < n ∧
        distToInt ((n : ℝ) * α) * distToInt ((n : ℝ) * β) < ε := by
  sorry

end OMA.S_mo_393198
