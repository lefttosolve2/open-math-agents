import Mathlib

/-!
# Logarithmic bound for a Diophantine equation

Source: https://mathoverflow.net/questions/228095
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

Question: let `a₁ ≥ a₂ ≥ a₃` be positive integers and let `N(a₁,a₂,a₃)` be the number of
solutions `(x₁,x₂,x₃)` in positive integers of `a₁/x₁ + a₂/x₂ + a₃/x₃ = 1`.
Show that `N(a₁,a₂,a₃) ≤ 6 a₁ a₂ (3 + ln(2 a₁))`.

`main` formalises exactly this sentence. The solution set is taken inside `ℕ × ℕ × ℕ` with all
three coordinates positive, the equation is read in `ℚ`, and since `Set.ncard` of an infinite set
is `0`, `main` also asserts that the solution set is finite.
-/

namespace OMA.S_mo_228095

theorem main : ∀ a₁ a₂ a₃ : ℕ, 0 < a₃ → a₃ ≤ a₂ → a₂ ≤ a₁ →
    {x : ℕ × ℕ × ℕ | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
      (a₁ : ℚ) / x.1 + (a₂ : ℚ) / x.2.1 + (a₃ : ℚ) / x.2.2 = 1}.Finite ∧
    (({x : ℕ × ℕ × ℕ | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
      (a₁ : ℚ) / x.1 + (a₂ : ℚ) / x.2.1 + (a₃ : ℚ) / x.2.2 = 1}.ncard : ℕ) : ℝ) ≤
      6 * (a₁ : ℝ) * a₂ * (3 + Real.log (2 * a₁)) := by sorry

end OMA.S_mo_228095
