import Mathlib

/-!
# In a finite abelian group, ∏_{g ∈ G} g = ∏_{g² = 1} g

The question: for a finite abelian group `G`, prove `∏_{g∈G} g = ∏_{g∈G, g²=1} g`. The elements with `g² ≠ 1` pair off with their inverses, which are different from them, so their product is `1`.

Source: https://math.stackexchange.com/questions/217027
-/

namespace OMA.S_mse_217027

theorem main : ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G], ∏ g : G, g = ∏ g ∈ Finset.univ.filter (fun g : G => g ^ 2 = 1), g := by
  sorry

end OMA.S_mse_217027
