import Mathlib

/-!
# Conjugation-equivariant splitting of the cotangent space from the augmentation ideal

MathOverflow question 345326 asks whether, for every affine algebraic group `G` over an
algebraically closed field `k` of characteristic zero, with coordinate Hopf algebra `A = k[G]`,
augmentation ideal `I = ker(ε : A → k)`, and conjugation action of `G` on `A` stabilizing `I`
and `I^2`, the canonical `G`-module projection `I → I / I^2` admits a `G`-equivariant `k`-linear
splitting `I / I^2 → I`.
-/

namespace OMA.S_mo_345326

open scoped TensorProduct

universe u

/-- The augmentation ideal `I = ker(ε)` of a commutative `k`-bialgebra `A`. -/
noncomputable def augmentationIdeal (k A : Type u) [CommRing k] [CommRing A]
    [Bialgebra k A] : Ideal A :=
  RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom

/-- The augmentation ideal `I` viewed as a `k`-submodule of `A`. -/
noncomputable def augSubmodule (k A : Type u) [CommRing k] [CommRing A]
    [Bialgebra k A] : Submodule k A :=
  (augmentationIdeal k A).restrictScalars k

/-- The squared augmentation ideal `I^2` viewed as a `k`-submodule of `I`. -/
noncomputable def augSqSubmodule (k A : Type u) [CommRing k] [CommRing A]
    [Bialgebra k A] : Submodule k (augSubmodule k A) :=
  ((augmentationIdeal k A ^ 2).restrictScalars k).comap (augSubmodule k A).subtype

/-- The cotangent space `I / I^2` at the identity (the dual `g*` of the Lie algebra of `G`). -/
abbrev CotangentSpace (k A : Type u) [CommRing k] [CommRing A]
    [Bialgebra k A] : Type u :=
  (augSubmodule k A) ⧸ (augSqSubmodule k A)

/-- The canonical `k`-linear projection `I → I / I^2`. -/
noncomputable def cotangentProj (k A : Type u) [CommRing k] [CommRing A]
    [Bialgebra k A] : augSubmodule k A →ₗ[k] CotangentSpace k A :=
  (augSqSubmodule k A).mkQ

/-- The conjugation action `(conj_g a)(h) = a(g⁻¹ h g)` of a `k`-point `g : A →ₐ[k] k` on the
coordinate Hopf algebra `A = k[G]`. -/
noncomputable def conjAction {k A : Type u} [CommRing k] [CommRing A]
    [HopfAlgebra k A] (g : A →ₐ[k] k) : A →ₐ[k] A :=
  let gInv : A →ₐ[k] k := g.comp (HopfAlgebra.antipodeAlgHom k A)
  let left : A ⊗[k] A →ₐ[k] A :=
    Algebra.TensorProduct.lift ((Algebra.ofId k A).comp gInv) (AlgHom.id k A)
      (fun _ _ => Commute.all _ _)
  let right : A ⊗[k] A →ₐ[k] A :=
    Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp g)
      (fun _ _ => Commute.all _ _)
  right.comp ((Bialgebra.comulAlgHom k A).comp (left.comp (Bialgebra.comulAlgHom k A)))

/-- A `k`-linear map `σ : I / I^2 → I` is a conjugation-equivariant splitting of `I → I / I^2`
if `cotangentProj ∘ σ = id` and `σ` intertwines the conjugation action of every `k`-point
`g : A →ₐ[k] k` of `G` on `I` and `I / I^2`. -/
def IsConjugationSplitting {k A : Type u} [CommRing k] [CommRing A]
    [HopfAlgebra k A] (σ : CotangentSpace k A →ₗ[k] augSubmodule k A) : Prop :=
  (∀ x : CotangentSpace k A, cotangentProj k A (σ x) = x) ∧
  (∀ (g : A →ₐ[k] k) (v : augSubmodule k A) (hv : conjAction g v.1 ∈ augSubmodule k A),
    (σ (cotangentProj k A ⟨conjAction g v.1, hv⟩)).1 =
      conjAction g (σ (cotangentProj k A v)).1)

/-- For every affine algebraic group over an algebraically closed field `k` of characteristic
zero (represented by its finitely generated commutative coordinate Hopf `k`-algebra `A`), the
canonical projection `I → I / I^2` from the augmentation ideal to the cotangent space at the
identity admits a conjugation-equivariant `k`-linear splitting. -/
theorem main :
    ∀ (k A : Type u) [Field k] [IsAlgClosed k] [CharZero k]
      [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A],
      ∃ σ : CotangentSpace k A →ₗ[k] augSubmodule k A, IsConjugationSplitting σ := by
  sorry

end OMA.S_mo_345326
