import Mathlib

/-!
# A pointwise limit of constant functions is constant

The question: suppose `(fₙ)` is a convergent sequence of constant functions on `D`; prove the limit function `f` is constant, or find a counterexample. It is constant: for any `x, y ∈ D` the sequences `fₙ(x)` and `fₙ(y)` coincide, so their limits `f(x)` and `f(y)` agree. Convergence is pointwise, with real values.

Source: https://math.stackexchange.com/questions/2456060
-/

namespace OMA.S_mse_2456060

theorem main : ∀ (D : Type) (fn : ℕ → D → ℝ) (f : D → ℝ), (∀ n x y, fn n x = fn n y) → (∀ x, Filter.Tendsto (fun n => fn n x) Filter.atTop (nhds (f x))) → ∀ x y, f x = f y := by
  sorry

end OMA.S_mse_2456060
