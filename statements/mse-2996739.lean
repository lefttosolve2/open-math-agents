import Mathlib

/-!
# If aH = bK for subgroups H and K, then H = K

The question: let `a`, `b` be elements of a group `G` and `H`, `K` subgroups with `aH = bK`; prove that `H = K`. The coset `aH` is written as the image of `H` under `x ↦ ax`. From `a = a·1 ∈ bK` write `a = b k₀`; for `h ∈ H`, `ah = b k₁`, so `h = k₀⁻¹ k₁ ∈ K`; the other inclusion is symmetric.

Source: https://math.stackexchange.com/questions/2996739
-/

namespace OMA.S_mse_2996739

theorem main : ∀ (G : Type*) [Group G] (a b : G) (H K : Subgroup G), (fun x => a * x) '' (H : Set G) = (fun x => b * x) '' (K : Set G) → H = K := by
  sorry

end OMA.S_mse_2996739
