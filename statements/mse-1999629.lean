import Mathlib

/-!
# If the diagonal {(g, g)} is normal in G × G, then G is abelian

The question: let `D = {(g, g) : g ∈ G}`; if `D` is a normal subgroup of `G × G`, prove that `G` is abelian. Here `D` is any subgroup of `G × G` whose underlying set is the diagonal. Conjugating `(b, b)` by `(a, 1)` gives `(aba⁻¹, b) ∈ D`, so `aba⁻¹ = b`.

Source: https://math.stackexchange.com/questions/1999629
-/

namespace OMA.S_mse_1999629

theorem main : ∀ (G : Type) [Group G] (D : Subgroup (G × G)), (D : Set (G × G)) = {p | p.1 = p.2} → D.Normal → ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_1999629
