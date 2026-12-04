import Mathlib

/-!
# Self-extensions over group rings and finite-index subgroups

Source: https://mathoverflow.net/questions/416063
Asked on MathOverflow, no answers.

Let `R` be a commutative ring, `G` a group such that the group ring `R[G]` is left
Noetherian, `H ≤ G` a subgroup of finite index, and `X` a finitely generated left
`R[G]`-module satisfying `Ext^i_{R[G]}(X, X) = 0` for all `i ≥ 1`.
The question asks whether `Ext^i_{R[H]}(X, X) = 0` must hold for all `i ≥ 1`, where
`X` is viewed as an `R[H]`-module by restriction of scalars.
-/

namespace OMA.S_mo_416063

open CategoryTheory Abelian

/-- Does vanishing of `Ext^i_{R[G]}(X, X)` for `i ≥ 1` imply vanishing of
`Ext^i_{R[H]}(X, X)` for `i ≥ 1` when `R[G]` is left Noetherian, `H ≤ G` has
finite index, and `X` is finitely generated over `R[G]`? -/
theorem main :
    ∀ (R G : Type) [CommRing R] [Group G] (H : Subgroup G) [H.FiniteIndex]
      [IsNoetherianRing (MonoidAlgebra R G)]
      (X : ModuleCat (MonoidAlgebra R G)) [Module.Finite (MonoidAlgebra R G) X],
      (∀ i : ℕ, 1 ≤ i → Subsingleton (Ext X X i)) →
        ∀ i : ℕ, 1 ≤ i →
          Subsingleton
            (Ext ((ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom R H.subtype)).obj X)
              ((ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom R H.subtype)).obj X) i) := by
  sorry

end OMA.S_mo_416063
