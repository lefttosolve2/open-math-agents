import Mathlib

/-!
# The intersection of a power set is empty

The question asks whether the intersection of the power set of `A` is always empty.
Formalized here: for a set `A`, `⋂₀ 𝒫 A = ∅`.

Source: https://math.stackexchange.com/questions/4679786
-/

namespace OMA.S_mse_4679786

theorem main : ∀ (α : Type) (A : Set α), ⋂₀ (𝒫 A) = ∅ := by
  sorry

end OMA.S_mse_4679786
