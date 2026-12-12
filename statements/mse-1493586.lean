import Mathlib

/-!
# If aₙ → a and b_{n+k} = a_{n+l} for all n, then bₙ → a

The question: let `lim a_n = a` and let `(b_n)` satisfy `b_{n+k} = a_{n+l}` for some `k, l ∈ ℕ` and all `n`; prove `lim b_n = a`. Stated for real sequences. Shifting the index does not change the limit: `(b_{n+k})` is `(a_{n+l})`, which tends to `a`.

Source: https://math.stackexchange.com/questions/1493586
-/

namespace OMA.S_mse_1493586

theorem main : ∀ (a b : ℕ → ℝ) (L : ℝ) (k l : ℕ), Filter.Tendsto a Filter.atTop (nhds L) → (∀ n, b (n + k) = a (n + l)) → Filter.Tendsto b Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_1493586
