import Mathlib

/-!
# A subgroup containing the commutator subgroup is normal

The question: if `H` is a subgroup of `G` containing the commutator subgroup `G'`, why is `H` normal, in particular for elements of `H` outside `G'`? Stated for any group `G`: `commutator G ≤ H` implies `H` is normal. For `n ∈ H` and `g ∈ G`, `gng⁻¹ = (gng⁻¹n⁻¹)·n` with `gng⁻¹n⁻¹ ∈ G' ⊆ H`.

Source: https://math.stackexchange.com/questions/2871947
-/

namespace OMA.S_mse_2871947

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G), commutator G ≤ H → H.Normal := by
  sorry

end OMA.S_mse_2871947
