import Mathlib

/-!
# f(n+1) = (1 + f + fg)/g, g(n+1) = (1 + g + fg)/f with f(1) = 1, g(1) = 2: f(2020) < 5

The question asks to prove `f(2020) < 5` for `f, g : ℕ → ℝ⁺` with `f(1) = 1`, `g(1) = 2`, `f(n+1) = (1 + f(n) + f(n)g(n))/g(n)` and `g(n+1) = (1 + g(n) + f(n)g(n))/f(n)`.
Formalized here with positive real values and the recurrences for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/3586069
-/

namespace OMA.S_mse_3586069

theorem main : ∀ f g : ℕ → ℝ, (∀ n, 0 < f n) → (∀ n, 0 < g n) → f 1 = 1 → g 1 = 2 → (∀ n, 1 ≤ n → f (n + 1) = (1 + f n + f n * g n) / g n) → (∀ n, 1 ≤ n → g (n + 1) = (1 + g n + f n * g n) / f n) → f 2020 < 5 := by
  sorry

end OMA.S_mse_3586069
