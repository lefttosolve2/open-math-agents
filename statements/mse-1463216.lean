import Mathlib

/-!
# Asymptotic value of card drawing game

Source: https://math.stackexchange.com/questions/1463216/asymptotic-value-of-card-drawing-game
Credit: @bufoproover

A deck with `r₀` red cards and `b₀` black cards is shuffled uniformly and revealed
one card at a time. A red card adds one dollar to your balance and a black card
subtracts one dollar. Debt is allowed. You may stop before the first card, after
any reveal, or when the deck is exhausted. The decision uses only the cards
already revealed and the known initial counts. The value `f(r₀,b₀)` is the
maximum expected balance at stopping, starting from zero.

With `r` red and `b` black cards remaining and `Δ = r₀ - b₀`, the balance is
`b - r + Δ`. The state value is defined by backward recursion as the maximum of
this balance and the expected state value after one more draw, with red and
black probabilities `r/(r+b)` and `b/(r+b)`. A color with no remaining cards
contributes zero to this expectation. At the empty deck the state value is `Δ`;
as in the source, the state value is extended by zero to negative counts.

What is the asymptotic behavior of `f(n,n)` and, more generally, of
`f(n+Δ,n)` for each fixed integer `Δ`? The stated answer is that
`f(n+Δ,n) / √(πn)` tends to `1 - α²`, where `0 < α < 1` and
`α = (1 - α²) exp(α²/2) ∫_{-∞}^α exp(-x²/2) dx` is Shepp's equation.
The integral is with respect to Lebesgue measure. The index `n` ranges over
natural numbers with `n+Δ ≥ 0`; the totalized quotient at `n = 0` does not
affect the limit. The balanced case is `Δ = 0`.
-/

namespace OMA.S_mse_1463216

open MeasureTheory

noncomputable def stateValue (Δ r b : ℤ) : ℝ :=
  if r < 0 ∨ b < 0 then 0
  else if r = 0 ∧ b = 0 then (Δ : ℝ)
  else
    max ((b : ℝ) - (r : ℝ) + (Δ : ℝ))
      ((if _hr : 0 < r then
          (r : ℝ) / ((r : ℝ) + (b : ℝ)) * stateValue Δ (r - 1) b
        else 0) +
       (if _hb : 0 < b then
          (b : ℝ) / ((r : ℝ) + (b : ℝ)) * stateValue Δ r (b - 1)
        else 0))
termination_by r.toNat + b.toNat
decreasing_by
  all_goals (simp_wf <;> omega)

noncomputable def gameValue (r₀ b₀ : ℤ) : ℝ :=
  stateValue (r₀ - b₀) r₀ b₀

theorem main :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      α = (1 - α ^ 2) * Real.exp (α ^ 2 / 2) *
        (∫ x in Set.Iic α, Real.exp (-(x ^ 2) / 2)) ∧
      ∀ Δ : ℤ,
        Filter.Tendsto
          (fun n : ℕ =>
            gameValue ((n : ℤ) + Δ) (n : ℤ) / Real.sqrt (Real.pi * (n : ℝ)))
          (Filter.atTop ⊓ Filter.principal {n : ℕ | 0 ≤ (n : ℤ) + Δ})
          (nhds (1 - α ^ 2)) := by
  sorry

end OMA.S_mse_1463216
