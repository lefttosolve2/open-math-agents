import Mathlib

/-!
# Every left coset aH is a right coset Ka of some subgroup K

The question asks to prove that for a subgroup `H` of a group `G` and an element `a`, there is a subgroup `K` of `G` with `aH = Ka`.
Formalized here with cosets as images of sets: `{a h | h ∈ H} = {k a | k ∈ K}`.

Source: https://math.stackexchange.com/questions/3037752
-/

namespace OMA.S_mse_3037752

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G) (a : G), ∃ K : Subgroup G, (fun h => a * h) '' (H : Set G) = (fun k => k * a) '' (K : Set G) := by
  sorry

end OMA.S_mse_3037752
