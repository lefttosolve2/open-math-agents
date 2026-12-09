import Mathlib

/-!
# If S and T have cardinality 𝔠, so does S ∪ T

The question: suppose that `S` and `T` each have cardinality `c` (the continuum). Show that `S ∪ T` also has cardinality `c`. Stated for subsets of a common type. `|S ∪ T| ≤ |S| + |T| = 𝔠 + 𝔠 = 𝔠`, and `|S ∪ T| ≥ |S| = 𝔠`.

Source: https://math.stackexchange.com/questions/716114
-/

namespace OMA.S_mse_716114

theorem main : ∀ (α : Type) (S T : Set α), Cardinal.mk S = Cardinal.continuum → Cardinal.mk T = Cardinal.continuum → Cardinal.mk ↥(S ∪ T) = Cardinal.continuum := by
  sorry

end OMA.S_mse_716114
