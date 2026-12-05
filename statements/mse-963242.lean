import Mathlib

/-!
# An element has a one-element conjugacy class iff it commutes with everything

The question: prove that an element `a` of a group is in a one-element conjugacy class if and only if it commutes with every element. The conjugacy class of `a` is `{gag⁻¹}`, so being a singleton means `gag⁻¹ = a` for all `g`; that is equivalent to `ga = ag` by multiplying by `g` on the right.

Source: https://math.stackexchange.com/questions/963242
-/

namespace OMA.S_mse_963242

theorem main : ∀ (G : Type) [Group G] (a : G), (∀ g : G, g * a * g⁻¹ = a) ↔ ∀ g : G, g * a = a * g := by
  sorry

end OMA.S_mse_963242
