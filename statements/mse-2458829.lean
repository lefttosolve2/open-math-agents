import Mathlib

/-!
# fₙ(x) = 1/(x + n) converges uniformly to 0 on [0, 1]

The question: show that `fₙ(x) = 1/(x + n)` converges uniformly on `0 ≤ x ≤ 1`. The limit is `0`, and `|fₙ(x)| ≤ 1/n` on `[0, 1]`. The index runs over `ℕ` along `atTop`; the value at `n = 0` does not affect uniform convergence.

Source: https://math.stackexchange.com/questions/2458829
-/

namespace OMA.S_mse_2458829

theorem main : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => 1 / (x + n)) (fun _ => 0) Filter.atTop (Set.Icc 0 1) := by
  sorry

end OMA.S_mse_2458829
