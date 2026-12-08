import Mathlib

/-!
# An eigenvalue of a projection P² = P is 0 or 1

The question: a projection operator satisfies `P² = P`; use this to find its eigenvalues. Stated for a linear operator on any vector space over a field: if `P² = P`, `v ≠ 0` and `Pv = μv`, then `μ = 0` or `μ = 1`. Applying `P` again gives `μ²v = μv`, so `μ(μ − 1) = 0`.

Source: https://math.stackexchange.com/questions/1157589
-/

namespace OMA.S_mse_1157589

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (P : Module.End K V), P * P = P → ∀ (μ : K) (v : V), v ≠ 0 → P v = μ • v → μ = 0 ∨ μ = 1 := by
  sorry

end OMA.S_mse_1157589
