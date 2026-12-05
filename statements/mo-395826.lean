import Mathlib

/-!
# Asymptotic behavior of infinite product of cosines

Source: https://mathoverflow.net/questions/395826
Credit: @marcusbuffett

On each horizontal line the magnitude is bounded above by its value on the
imaginary axis. It has no positive lower bound even arbitrarily far along
the positive real direction.
-/

namespace OMA.S_mo_395826

noncomputable def factor (z : ℂ) (n : ℕ) : ℂ := Complex.cos (z / (2 * (n : ℂ) + 1))

noncomputable def F (z : ℂ) : ℂ := ∏' n, factor z n

theorem main :
    (∀ z : ℂ, Multipliable (factor z)) ∧
    (∀ x y : ℝ, ‖F ((x : ℂ) + y * Complex.I)‖ ≤ ‖F ((y : ℂ) * Complex.I)‖) ∧
    (∀ y a ε : ℝ, 0 < ε → ∃ x : ℝ, a ≤ x ∧ ‖F ((x : ℂ) + y * Complex.I)‖ < ε) := by
  sorry

end OMA.S_mo_395826
