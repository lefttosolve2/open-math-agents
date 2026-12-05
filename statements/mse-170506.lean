import Mathlib

/-!
# Images of intersections and unions

The question asks whether the image of an intersection of a family of sets is contained in the intersection of the images, whether the image of a union equals the union of the images, and in its title whether images preserve arbitrary intersections.
Formalized here: for every function and every indexed family the image of the intersection is contained in the intersection of the images and the image of the union equals the union of the images, while equality for intersections fails in general.

Source: https://math.stackexchange.com/questions/170506
-/

namespace OMA.S_mse_170506

theorem main : (∀ (S T Λ : Type) (f : S → T) (A : Λ → Set S),
      f '' (⋂ i, A i) ⊆ ⋂ i, f '' (A i) ∧ f '' (⋃ i, A i) = ⋃ i, f '' (A i)) ∧
    ¬ (∀ (S T Λ : Type) (f : S → T) (A : Λ → Set S), f '' (⋂ i, A i) = ⋂ i, f '' (A i)) := by
  sorry

end OMA.S_mse_170506
