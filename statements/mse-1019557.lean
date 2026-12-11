import Mathlib

/-!
# x² ∈ H for all x iff every element of G/H is its own inverse

The question: let `H` be a normal subgroup of `G`; prove that `x² ∈ H` for every `x ∈ G` if and only if every element of `G/H` is its own inverse. In `G/H`, `(xH)⁻¹ = xH` iff `(xH)² = x²H = H` iff `x² ∈ H`.

Source: https://math.stackexchange.com/questions/1019557
-/

namespace OMA.S_mse_1019557

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G) [H.Normal], (∀ x : G, x ^ 2 ∈ H) ↔ ∀ y : G ⧸ H, y⁻¹ = y := by
  sorry

end OMA.S_mse_1019557
