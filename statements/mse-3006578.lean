import Mathlib

/-!
# If Σ u_k² < 1, then Σ 2^{−k}/(1 + 3^{−k} − u_k) converges

The question: show that if `Σ_{k≥1} u_k² < 1` then `Σ_{k≥1} 2^{−k}/(1 + 3^{−k} − u_k) < ∞`. The index `k ≥ 1` is written `k + 1` with `k : ℕ`, and `2^{−k}` as `(1/2)^k`. Since `u_k² → 0`, eventually `u_k < 1/2`, so the denominator is at least `1/2` and the term is between `0` and `2·2^{−k}`.

Source: https://math.stackexchange.com/questions/3006578
-/

namespace OMA.S_mse_3006578

theorem main : ∀ u : ℕ → ℝ, Summable (fun k : ℕ => u (k + 1) ^ 2) → ∑' k : ℕ, u (k + 1) ^ 2 < 1 → Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) / (1 + (1 / 3 : ℝ) ^ (k + 1) - u (k + 1))) := by
  sorry

end OMA.S_mse_3006578
