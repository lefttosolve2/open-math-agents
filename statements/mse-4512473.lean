import Mathlib

/-!
# If xH = yK for subgroups H, K of G, then H = K

The question: `H, K` are subgroups of `G`; show that if `G` has elements `x, y` with `xH = yK`, then `H = K`. The coset equality `xH = yK` is written elementwise: `g = xh` for some `h ∈ H` iff `g = yk` for some `k ∈ K`. From `x ∈ yK` and `xh ∈ yK`: `x = yk₁`, `xh = yk₂`, so `h = k₁⁻¹k₂ ∈ K`; the other inclusion is symmetric.

Source: https://math.stackexchange.com/questions/4512473
-/

namespace OMA.S_mse_4512473

theorem main : ∀ (G : Type) [Group G] (H K : Subgroup G) (x y : G), (∀ g : G, (∃ h ∈ H, g = x * h) ↔ (∃ k ∈ K, g = y * k)) → H = K := by
  sorry

end OMA.S_mse_4512473
