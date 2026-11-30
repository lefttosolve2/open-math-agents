import Mathlib

/-!
# Does the coefficient recurrence force all successive ratios to decrease?

Source: Godzilla, MathOverflow question 446017 and the author's clarification,
https://mathoverflow.net/questions/446017 (May 2023, CC BY-SA 4.0).
The question here is about the recurrence **alone**, not additional physical
boundary conditions. The recurrence starts at `n = 0`. Negative-index
coefficients are zero by convention, so the nonnegative coefficients alone are
listed. Positive ratios and a nonzero initial coefficient exclude the identically
zero solution, for which a ratio is undefined. For nonnegative `|a n|`, the
root-limsup being zero is equivalent to eventual domination by every `t^n`, `t > 0`.
Formalization: @AndrewG179.
-/
namespace OMA.S_mo_446017

theorem main : ∀ (E : ℝ) (a f : ℕ → ℝ), a 0 ≠ 0 →
    (∀ n : ℕ, ((n : ℝ) + 3) * (n + 2) * a (n+2) + 2 * a (n+1) = 2 * |E| * a n) →
    (∀ t : ℝ, 0 < t → ∃ N : ℕ, ∀ n ≥ N, |a n| < t^n) →
    (∀ n, 0 < f (n+1)) → (∀ n, a (n+1) = -f (n+1) * a n) →
    ∀ n : ℕ, 0 < n → f (n+1) < f n := by
  sorry

end OMA.S_mo_446017
