import Mathlib

/-!
# If Ha ⊆ Kb for subgroups H, K, then H ⊆ K

The question: if `Ha ⊆ Kb` for some `a, b ∈ G`, show that `H ⊆ K`. Right cosets are stated as images `{ha : h ∈ H}`. From `a = 1·a ∈ Kb`, `a = k₀b`; for `h ∈ H`, `ha = kb` with `k ∈ K`, so `h = (kb)(k₀b)⁻¹ = kk₀⁻¹ ∈ K`.

Source: https://math.stackexchange.com/questions/1268588
-/

namespace OMA.S_mse_1268588

theorem main : ∀ (G : Type) [Group G] (H K : Subgroup G) (a b : G), (fun h => h * a) '' (H : Set G) ⊆ (fun k => k * b) '' (K : Set G) → H ≤ K := by
  sorry

end OMA.S_mse_1268588
