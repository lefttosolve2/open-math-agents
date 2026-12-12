import Mathlib

/-!
# If ∑ aₙ/bₙ and ∑ aₙ²/bₙ² converge, then ∑ aₙ/(bₙ + aₙ) converges

The question: with `aₙ(aₙ + bₙ) ≠ 0` and both `∑ aₙ/bₙ` and `∑ aₙ²/bₙ²` convergent, prove that `∑ aₙ/(bₙ + aₙ)` converges. Added hypothesis: `bₙ ≠ 0`, which the question assumes by writing `aₙ/bₙ` (in Lean `x/0 = 0`). Indexed from `0`. With `xₙ = aₙ/bₙ`: `aₙ/(bₙ + aₙ) = xₙ − xₙ²/(1 + xₙ)`, and since `xₙ → 0`, eventually `|xₙ²/(1 + xₙ)| ≤ 2xₙ²`.

Source: https://math.stackexchange.com/questions/2154959
-/

namespace OMA.S_mse_2154959

theorem main : ∀ a b : ℕ → ℝ, (∀ n, b n ≠ 0) → (∀ n, a n * (a n + b n) ≠ 0) → Summable (fun n => a n / b n) → Summable (fun n => a n ^ 2 / b n ^ 2) → Summable (fun n => a n / (b n + a n)) := by
  sorry

end OMA.S_mse_2154959
