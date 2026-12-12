import Mathlib

/-!
# If x₁ + ⋯ + x_m = k, then C(k, 2) ≥ Σ C(xᵢ, 2)

The question: for natural numbers `xᵢ` with `Σ xᵢ = k`, show `C(k, 2) ≥ Σ C(xᵢ, 2)`. The statement takes any finite family. Since `C(m + 1, 2) = C(m, 2) + m`, induction on `b` gives `C(a, 2) + C(b, 2) ≤ C(a + b, 2)`, and induction on the family finishes.

Source: https://math.stackexchange.com/questions/3003322
-/

namespace OMA.S_mse_3003322

theorem main : ∀ (ι : Type*) (s : Finset ι) (x : ι → ℕ), ∑ i ∈ s, (x i).choose 2 ≤ (∑ i ∈ s, x i).choose 2 := by
  sorry

end OMA.S_mse_3003322
