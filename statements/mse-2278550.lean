import Mathlib

/-!
# The inverses of the elements of a right coset Hg form the left coset g⁻¹H

The question: let `H ≤ G` and `Hg` a right coset of `H` in `G`; prove `{k⁻¹ | k ∈ Hg}` is a left coset of `H`. It is the left coset `g⁻¹H`, since `(hg)⁻¹ = g⁻¹h⁻¹` and `H` is closed under inverses. The cosets are written out as sets.

Source: https://math.stackexchange.com/questions/2278550
-/

namespace OMA.S_mse_2278550

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G) (g : G), {y : G | ∃ k : G, (∃ h ∈ H, k = h * g) ∧ y = k⁻¹} = {y : G | ∃ h ∈ H, y = g⁻¹ * h} := by
  sorry

end OMA.S_mse_2278550
