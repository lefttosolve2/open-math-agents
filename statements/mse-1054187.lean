import Mathlib

/-!
# H is normal iff ab ∈ H implies ba ∈ H

The question: prove that a subgroup `H` of `G` is normal if and only if for all `a, b ∈ G`, `ab ∈ H` implies `ba ∈ H`. Forward: `ba = a⁻¹(ab)a`. Backward: for `n ∈ H` and `g ∈ G`, `(ng⁻¹)g = n ∈ H`, so `g(ng⁻¹) = gng⁻¹ ∈ H`.

Source: https://math.stackexchange.com/questions/1054187
-/

namespace OMA.S_mse_1054187

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G), H.Normal ↔ ∀ a b : G, a * b ∈ H → b * a ∈ H := by
  sorry

end OMA.S_mse_1054187
