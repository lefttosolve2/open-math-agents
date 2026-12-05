import Mathlib

/-!
# Orthogonal embeddings of cubic graphs of large girth

The final question in Wolfgang's MathOverflow post asks whether a girth threshold suffices
for a bendless orthogonal embedding of a finite cubic graph in three dimensions.

Source: https://mathoverflow.net/questions/324944
Credit: @proxical
-/

namespace OMA.S_mo_324944

/-- Vertices have distinct images. Each edge is an axis-parallel segment that contains only its
own vertices, and distinct edges can meet only at a common endpoint. -/
def OrthogonallyEmbeddable {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : V ↪ (Fin 3 → ℝ),
    (∀ ⦃u v⦄, G.Adj u v → ∃ i : Fin 3, ∀ j : Fin 3, j ≠ i → f u j = f v j) ∧
    (∀ ⦃u v w⦄, G.Adj u v → f w ∈ segment ℝ (f u) (f v) → w = u ∨ w = v) ∧
    (∀ ⦃u v x y⦄, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
      ∀ ⦃p⦄, p ∈ segment ℝ (f u) (f v) → p ∈ segment ℝ (f x) (f y) →
        ∃ w : V, (w = u ∨ w = v) ∧ (w = x ∨ w = y) ∧ p = f w)

open scoped Classical in
/-- Does some girth threshold guarantee an orthogonal embedding for every finite cubic graph? -/
theorem main :
    ∃ g₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.IsRegularOfDegree 3 → (g₀ : ℕ∞) ≤ G.egirth → OrthogonallyEmbeddable G := by
  sorry

end OMA.S_mo_324944
