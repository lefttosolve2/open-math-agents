import Mathlib

/-!
# If every left coset xH lies in some right coset Hy, then H is normal

The question: let `H ≤ G` be such that for each `x ∈ G` there is `y ∈ G` with `xH ⊆ Hy`; must `H` be normal (the asker knows this for finite `G`)? Stated for an arbitrary group: yes. The inclusion `xH ⊆ Hy` is written as: every `x * h` with `h ∈ H` equals `h' * y` for some `h' ∈ H`. From `x = h₀y` we get `y = h₀⁻¹x`, and then `xnx⁻¹ = h₁h₀⁻¹ ∈ H` for `n ∈ H`.

Source: https://math.stackexchange.com/questions/283014
-/

namespace OMA.S_mse_283014

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G), (∀ x : G, ∃ y : G, ∀ h ∈ H, ∃ h' ∈ H, x * h = h' * y) → H.Normal := by
  sorry

end OMA.S_mse_283014
