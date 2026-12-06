import Mathlib

/-!
# f is continuous iff f⁺ = max(f, 0) and f⁻ = max(−f, 0) are continuous

The question: for `D ⊆ ℝ` and `f : D → ℝ`, prove `f` is continuous iff `f₊` and `f₋` are, where `f₊(x) = f(x)` if `f(x) ≥ 0` and `0` otherwise, and `f₋(x) = −f(x)` if `f(x) ≤ 0` and `0` otherwise. These are `max(f, 0)` and `max(−f, 0)`; `f = f₊ − f₋`. `D` carries the subspace topology.

Source: https://math.stackexchange.com/questions/2332923
-/

namespace OMA.S_mse_2332923

theorem main : ∀ (D : Set ℝ) (f : D → ℝ), Continuous f ↔ (Continuous (fun x => max (f x) 0) ∧ Continuous (fun x => max (-f x) 0)) := by
  sorry

end OMA.S_mse_2332923
