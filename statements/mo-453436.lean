import Mathlib

/-!
# Is the preimage of a Hopf subalgebra a Hopf subalgebra?

Source: https://mathoverflow.net/questions/453436
Problem posted on MathOverflow (CC BY-SA 4.0).

Let `F` and `G` be Hopf algebras over a field `k`, let `φ : F → G` be a morphism of Hopf
algebras and let `H ⊆ G` be a Hopf subalgebra. Is the preimage `φ⁻¹(H)` a Hopf subalgebra
of `F`?

The answer is no. For a surjective group homomorphism `ℤ/4 → ℤ/2` and `H = k · 1`, the
preimage of `H` in `k[ℤ/4]` contains `[1] - [3]` but is not closed under comultiplication
(this example was given in the comments on the MathOverflow thread).

Conventions:
* A morphism of Hopf algebras is a bialgebra homomorphism `F →ₐc[k] G` (a bialgebra map between
  Hopf algebras automatically commutes with the antipodes).
* A Hopf subalgebra of `A` is a subalgebra `S` such that `Δ(S) ⊆ S ⊗ S` (the image of
  `S ⊗ S → A ⊗ A`, injective over a field) and `S(S) ⊆ S` for the antipode `S`; the counit and
  the unit are then inherited automatically.
-/

namespace OMA.S_mo_453436

/-- `S` is a Hopf subalgebra: closed under comultiplication and under the antipode. -/
def IsHopfSubalgebra {k A : Type} [Field k] [Ring A] [HopfAlgebra k A]
    (S : Subalgebra k A) : Prop :=
  (∀ x ∈ S, CoalgebraStruct.comul (R := k) x ∈
      LinearMap.range (TensorProduct.map S.val.toLinearMap S.val.toLinearMap)) ∧
    ∀ x ∈ S, HopfAlgebraStruct.antipode k x ∈ S

/-- The preimage of a Hopf subalgebra under a morphism of Hopf algebras need not be a Hopf
subalgebra. -/
theorem main : ¬ ∀ (k F G : Type) [Field k] [Ring F] [Ring G] [HopfAlgebra k F]
    [HopfAlgebra k G] (φ : F →ₐc[k] G) (H : Subalgebra k G),
    IsHopfSubalgebra H → IsHopfSubalgebra (H.comap (φ : F →ₐ[k] G)) := by
  sorry

end OMA.S_mo_453436
