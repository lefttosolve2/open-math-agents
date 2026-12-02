import Mathlib

namespace OMA.S_mo_481910
open Module

/-- The adjoint group in its linear representation. In characteristic zero the
unipotent bracket-preserving automorphisms generate the adjoint group of a
complex simple Lie algebra. This description avoids choosing an isogeny type. -/
def adjGroup (L : Type) [LieRing L] [LieAlgebra ℂ L] : Subgroup (L ≃ₗ[ℂ] L) :=
  Subgroup.closure {g | (∀ x y : L, g ⁅x,y⁆ = ⁅g x,g y⁆) ∧
    IsNilpotent (g.toLinearMap - LinearMap.id)}

/-- The intersection pulled back to the fixed Cartan before applying the frame. -/
def fiber {L : Type} [LieRing L] [LieAlgebra ℂ L] (U : Submodule ℂ L)
    (T : LieSubalgebra ℂ L) (g : L ≃ₗ[ℂ] L) : Submodule ℂ L :=
  T.toSubmodule ⊓ U.comap g.toLinearMap

/-- The largest allowable dimension is the dimension of the Lie algebra
minus its rank. In type A this gives n squared minus n. -/
theorem main :
    ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
      [LieAlgebra.IsSimple ℂ L] (U : Submodule ℂ L),
      (∃ T : LieSubalgebra ℂ L, T.IsCartanSubalgebra ∧ Disjoint U T.toSubmodule) ↔
      finrank ℂ U + LieAlgebra.rank ℂ L ≤ finrank ℂ L := by
  sorry
end OMA.S_mo_481910
