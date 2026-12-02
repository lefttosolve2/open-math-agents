import Mathlib

/-!
# xH = H if and only if x ∈ H

The question asks for a proof that for a subgroup `H` of a group, `xH = H` if and only if `x ∈ H`.
Formalized here: for a subgroup `H` of a group `G` and `x : G`, the left translate `{x * h | h ∈ H}` equals `H` iff `x ∈ H`.

Source: https://math.stackexchange.com/questions/2144831
-/

namespace OMA.S_mse_2144831

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G) (x : G), ((fun h => x * h) '' (H : Set G) = (H : Set G)) ↔ x ∈ H := by
  sorry

end OMA.S_mse_2144831
