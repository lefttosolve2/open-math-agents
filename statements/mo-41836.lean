import Mathlib

namespace OMA.S_mo_41836

/-- Nakayama's Lemma: if `N` is a finitely generated submodule of an `R`-module `M`,
`I` is an ideal contained in the Jacobson radical of `R`, and `N ≤ I • N`, then `N = ⊥`. -/
theorem main :
    ∀ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
      (I : Ideal R) (N : Submodule R M),
      N.FG → N ≤ I • N → I ≤ (⊥ : Ideal R).jacobson → N = ⊥ := by
  sorry

end OMA.S_mo_41836
