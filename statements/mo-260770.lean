import Mathlib

/-!
# Convergence of probability generating functions on `[0, 1]`

Source: https://mathoverflow.net/questions/260770

Question (MathOverflow 260770). Let `X_n` and `X` be random variables with values in
`{0, 1, 2, …}`, with probability generating functions `ψ_{X_n}(z) = ∑ z^k P(X_n = k)` and
`ψ_X`. Suppose `ψ_{X_n}(z) → ψ_X(z)` for all `z ≤ 1` (the generating functions need not
converge beyond `1`). Does `X_n → X` in distribution?

`main` states that the answer is yes, already when the convergence is only assumed for
`z ∈ [0, 1]`.

Conventions:
* `p n k = P(X_n = k)` and `q k = P(X = k)`: nonnegative, each summing to `1`.
* For variables with values in `ℕ`, convergence in distribution means
  `P(X_n ≤ k) → P(X ≤ k)` for every `k ∈ ℕ` (the distribution functions are constant between
  integers).
-/

namespace OMA.S_mo_260770

open Filter Topology

/-- If the generating functions converge on `[0, 1]`, then `P(X_n ≤ k) → P(X ≤ k)` for
every `k`. -/
theorem main :
    ∀ (p : ℕ → ℕ → ℝ) (q : ℕ → ℝ),
      (∀ n k, 0 ≤ p n k) → (∀ n, HasSum (p n) 1) → (∀ k, 0 ≤ q k) → HasSum q 1 →
      (∀ z ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun n => ∑' k, p n k * z ^ k) atTop (𝓝 (∑' k, q k * z ^ k))) →
      ∀ k, Tendsto (fun n => ∑ j ∈ Finset.range (k + 1), p n j) atTop
        (𝓝 (∑ j ∈ Finset.range (k + 1), q j)) := by
  sorry

end OMA.S_mo_260770
