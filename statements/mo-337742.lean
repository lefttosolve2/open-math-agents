import Mathlib

namespace OMA.S_mo_337742

open scoped TensorProduct

/-- Complete reducibility, expressed by an equivariant projection onto every submodule. -/
def CompletelyReducible (F L V : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    [AddCommGroup V] [Module F V] [LieRingModule L V] [LieModule F L V] : Prop :=
  ∀ U : LieSubmodule F L V, ∃ P : V →ₗ[F] V,
    (∀ v, P v ∈ U) ∧ (∀ v ∈ U, P v = v) ∧ ∀ (x : L) (v : V), P ⁅x, v⁆ = ⁅x, P v⁆

/-- Complete reducibility descends along an arbitrary field extension. -/
theorem main :
    ∀ (F K L V : Type*) [Field F] [Field K] [Algebra F K]
      [LieRing L] [LieAlgebra F L] [AddCommGroup V] [Module F V] [Module.Finite F V]
      [LieRingModule L V] [LieModule F L V],
      CompletelyReducible K (K ⊗[F] L) (K ⊗[F] V) → CompletelyReducible F L V := by
  sorry

end OMA.S_mo_337742
