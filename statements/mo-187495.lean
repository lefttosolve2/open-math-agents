import Mathlib

/-!
# Invariant mixed tensors for a simple Lie algebra

MathOverflow 187495, Whitehead's second Lemma and invariants of exterior square.
https://mathoverflow.net/questions/187495/whiteheads-second-lemma-and-invariants-of-exterior-square

For the mixed skew summand in the exterior square of the direct sum of the adjoint
module and V, use its canonical model L ⊗ V. The identification sends a pure
tensor to the corresponding antisymmetrized tensor in the two mixed summands.
A one-dimensional Lie submodule occurs exactly when the irreducible module V
is adjoint.
-/

namespace OMA.S_mo_187495

open scoped TensorProduct

theorem main : ∀ (k L V : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [LieRing L] [LieAlgebra k L] [Module.Finite k L] [LieAlgebra.IsSimple k L]
    [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
    [Module.Finite k V] [LieModule.IsIrreducible k L V],
    (∃ N : LieSubmodule k L (L ⊗[k] V), Module.finrank k N = 1) ↔
      Nonempty (L ≃ₗ⁅k,L⁆ V) := by
  sorry

end OMA.S_mo_187495
