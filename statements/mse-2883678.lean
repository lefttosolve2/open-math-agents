import Mathlib

/-!
# If m/n = p/q, then (b^m)^{1/n} = (b^p)^{1/q}

The question: fix `b > 1`; if `m, n, p, q` are integers with `n > 0`, `q > 0` and `m/n = p/q`, prove that `(b^m)^{1/n} = (b^p)^{1/q}`. The `n`-th root is the real power `1/n`. Both sides equal `b^{m/n}`, since `(b^m)^{1/n} = b^{m · (1/n)}` for `b > 0`.

Source: https://math.stackexchange.com/questions/2883678
-/

namespace OMA.S_mse_2883678

theorem main : ∀ (b : ℝ) (m p : ℤ) (n q : ℕ), 1 < b → 0 < n → 0 < q → (m : ℝ) / n = (p : ℝ) / q → (b ^ m) ^ (1 / (n : ℝ)) = (b ^ p) ^ (1 / (q : ℝ)) := by
  sorry

end OMA.S_mse_2883678
