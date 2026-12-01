import Mathlib

/-!
# The spectra of Hodge-Laplace operators

Source: https://mathoverflow.net/questions/461948
Credit: @bry789123-star

For linear maps `f : X → Y`, `g : Y → Z` between finite-dimensional real inner product
spaces with `g ∘ f = 0`, and the Hodge-Laplace operator `Δ = f ∘ fᵗ + gᵗ ∘ g` (`ᵗ` is the
transpose, i.e. the adjoint for the inner products), the post states the classical observation
that `ker g = img f ⊕ ker Δ` (internal direct sum), so that the map
`ker Δ → ker g / img f` induced by the inclusion `ker Δ ⊆ ker g` is an isomorphism.
The post's actual question (how the spectrum of `Δ` varies with the inner products) is not
what is stated here.
-/

namespace OMA.S_mo_461948

theorem main : ∀ (X Y Z : Type)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (f : X →ₗ[ℝ] Y) (g : Y →ₗ[ℝ] Z), g ∘ₗ f = 0 →
    let Δ : Y →ₗ[ℝ] Y := f ∘ₗ LinearMap.adjoint f + LinearMap.adjoint g ∘ₗ g
    (LinearMap.range f ⊔ LinearMap.ker Δ = LinearMap.ker g ∧
      Disjoint (LinearMap.range f) (LinearMap.ker Δ)) ∧
    ∃ h : LinearMap.ker Δ ≤ LinearMap.ker g,
      Function.Bijective
        ((Submodule.comap (LinearMap.ker g).subtype (LinearMap.range f)).mkQ ∘ₗ
          Submodule.inclusion h) := by
  sorry

end OMA.S_mo_461948
