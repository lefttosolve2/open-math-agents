import Mathlib

/-!
# H^2 = H for a subgroup H

The question asks for a proof that for a subgroup `H` of a group `G`, the product set `H^2 = HH` equals `H`.
Formalized here: `{x | ∃ a ∈ H, ∃ b ∈ H, a * b = x} = H` as sets.

Source: https://math.stackexchange.com/questions/142746
-/

namespace OMA.S_mse_142746

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G), {x : G | ∃ a ∈ H, ∃ b ∈ H, a * b = x} = (H : Set G) := by
  sorry

end OMA.S_mse_142746
