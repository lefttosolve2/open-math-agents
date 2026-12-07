import Mathlib

/-!
# No strictly increasing multiplicative f : ℕ → ℕ has f(2) = 3

The question: show that there is no strictly increasing `f` from the natural numbers to the natural numbers with `f(2) = 3` and `f(ab) = f(a)f(b)`. The statement asks monotonicity and multiplicativity only on the positive integers. Then `f(8) = 27 < f(9) = f(3)²` forces `f(3) ≥ 6`, while `f(243) = f(3)⁵ < f(256) = 3⁸ = 6561` forces `f(3)⁵ < 6561 < 6⁵`.

Source: https://math.stackexchange.com/questions/3005725
-/

namespace OMA.S_mse_3005725

theorem main : ¬ ∃ f : ℕ → ℕ, StrictMonoOn f (Set.Ici 1) ∧ f 2 = 3 ∧ ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → f (a * b) = f a * f b := by
  sorry

end OMA.S_mse_3005725
