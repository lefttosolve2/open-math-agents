import Mathlib

/-!
# If aₙ ≥ 0 decreases and Σ aₙ converges, then Σ n(aₙ − aₙ₊₁) converges

The question: let `Σ aₙ` converge with `aₙ ≥ 0` decreasing; prove that `Σ n(aₙ − aₙ₊₁)` converges. Indices are shifted to start at `0`, so the `n`-th term is `(n + 1)(aₙ − aₙ₊₁)`. The terms are nonnegative and the partial sums equal `Σ_{k<n} a_k − n aₙ ≤ Σ a`.

Source: https://math.stackexchange.com/questions/3052073
-/

namespace OMA.S_mse_3052073

theorem main : ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → Antitone a → Summable a → Summable (fun n : ℕ => ((n : ℝ) + 1) * (a n - a (n + 1))) := by
  sorry

end OMA.S_mse_3052073
