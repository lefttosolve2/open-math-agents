import Mathlib

/-!
# Dual of the module of Kähler differentials and Weil restriction

Source: https://mathoverflow.net/questions/385928

Let `k` be a commutative ring, `A` a finitely presented `k`-algebra, and `K` a finite-rank free
`k`-algebra. Let `B = A ⋊_k K` together with `ι : A →ₐ[k] B ⊗[k] K` represent the Weil restriction
functor `R ↦ (A →ₐ[k] R ⊗[k] K)` on commutative `k`-algebras (so `ι` corresponds to `id : B → B`).

The post asks whether there is an isomorphism of `B`-modules
`Ω[B⁄k]⋆ ≃ₗ[B] (B ⊗[k] K) ⊗[A] Ω[A⁄k]⋆`,
where `B ⊗[k] K` is an `A`-algebra via `ι` and `B` acts on `(B ⊗[k] K) ⊗[A] Ω[A⁄k]⋆` by
restriction of scalars along `x ↦ x ⊗ 1` (acting on the left tensor factor `B ⊗[k] K`).
-/

open scoped TensorProduct

namespace OMA.S_mo_385928

/-- `(B, ι)` represents the Weil restriction functor `R ↦ (A →ₐ[k] R ⊗[k] K)` on commutative
`k`-algebras, with `ι : A →ₐ[k] B ⊗[k] K` corresponding to `id : B →ₐ[k] B`. -/
def IsWeilRestriction (k A K B : Type)
    [CommRing k] [CommRing A] [Algebra k A]
    [CommRing K] [Algebra k K]
    [CommRing B] [Algebra k B]
    (ι : A →ₐ[k] B ⊗[k] K) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R],
    Function.Bijective
      (fun f : B →ₐ[k] R =>
        (Algebra.TensorProduct.map f (AlgHom.id k K)).comp ι)

/-- Does the dual of the module of Kähler differentials of the Weil restriction `B = A ⋊_k K`
always satisfy `Ω[B⁄k]⋆ ≃ₗ[B] (B ⊗[k] K) ⊗[A] Ω[A⁄k]⋆`? -/
theorem main :
    ∀ (k A K B : Type)
      [CommRing k] [CommRing A] [Algebra k A] [Algebra.FinitePresentation k A]
      [CommRing K] [Algebra k K] [Module.Free k K] [Module.Finite k K]
      [CommRing B] [Algebra k B] (ι : A →ₐ[k] B ⊗[k] K),
      IsWeilRestriction k A K B ι →
      letI : Algebra A (B ⊗[k] K) := ι.toAlgebra
      Nonempty (Module.Dual B (Ω[B⁄k]) ≃ₗ[B] ((B ⊗[k] K) ⊗[A] Module.Dual A (Ω[A⁄k]))) := by
  sorry

end OMA.S_mo_385928
