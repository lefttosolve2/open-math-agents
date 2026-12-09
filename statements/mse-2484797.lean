import Mathlib

/-!
# If a right coset Hg equals some left coset of H, then Hg = gH and g normalizes H

The question: let `H ≤ G` and `g ∈ G`; prove that if the right coset `Hg` equals some left coset of `H`, then it equals `gH`, and `g ∈ N_G(H)`. Cosets are written as images of `H` under `h ↦ h g` and `h ↦ k h`; the normalizer is `Subgroup.normalizer` of the underlying set of `H`. Since `g ∈ Hg = kH`, the left cosets `kH` and `gH` meet, so they are equal.

Source: https://math.stackexchange.com/questions/2484797
-/

namespace OMA.S_mse_2484797

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G) (g : G), (∃ k : G, (fun h => h * g) '' (H : Set G) = (fun h => k * h) '' (H : Set G)) → (fun h => h * g) '' (H : Set G) = (fun h => g * h) '' (H : Set G) ∧ g ∈ Subgroup.normalizer (H : Set G) := by
  sorry

end OMA.S_mse_2484797
