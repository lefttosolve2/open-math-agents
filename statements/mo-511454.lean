import Mathlib

/-!
# Star closure of left coideal subalgebras of finite Kac algebras

Source https://mathoverflow.net/questions/511454

We express the C*-Hopf algebra condition using the normalized faithful
tracial Haar state. Every finite quantum group has such a state. Conversely,
its inner product `h (star x * y)` gives the faithful left regular
star representation and the resulting C*-norm in finite dimension.

See Franz and Skalski, *A new characterisation of idempotent states on finite
and compact quantum groups*, §2, for the finite-dimensional Haar properties.
https://www.numdam.org/item/CRMATH_2009__347_17-18_991_0/
-/

open Bialgebra Algebra.TensorProduct
open scoped TensorProduct

namespace OMA.S_mo_511454

/-- A unital subalgebra `K ⊆ H` is a left coideal when `Δ(K) ⊆ H ⊗ K`. -/
def IsLeftCoidealSubalgebra {H : Type} [Semiring H] [HopfAlgebra ℂ H]
    (K : Subalgebra ℂ H) : Prop :=
  ∀ k ∈ K, comulAlgHom ℂ H k ∈ Set.range (map (AlgHom.id ℂ H) K.val)

noncomputable def haarSliceLeft {H : Type} [Ring H] [Algebra ℂ H]
    (h : H →ₗ[ℂ] ℂ) : (H ⊗[ℂ] H) →ₗ[ℂ] H :=
  (TensorProduct.lid ℂ H).toLinearMap.comp (h.rTensor H)

noncomputable def haarSliceRight {H : Type} [Ring H] [Algebra ℂ H]
    (h : H →ₗ[ℂ] ℂ) : (H ⊗[ℂ] H) →ₗ[ℂ] H :=
  (TensorProduct.rid ℂ H).toLinearMap.comp (h.lTensor H)

/-- The normalized faithful tracial Haar state of a finite Kac algebra. -/
structure IsFaithfulTracialHaar {H : Type} [Ring H] [HopfAlgebra ℂ H] [StarRing H]
    (h : H →ₗ[ℂ] ℂ) : Prop where
  normalized : h 1 = 1
  trace : ∀ a b : H, h (a * b) = h (b * a)
  leftInvariant : ∀ a : H, haarSliceLeft h (comulAlgHom ℂ H a) = h a • (1 : H)
  rightInvariant : ∀ a : H, haarSliceRight h (comulAlgHom ℂ H a) = h a • (1 : H)
  hermitian : ∀ a : H, h (star a) = star (h a)
  positive : ∀ a : H, 0 ≤ (h (star a * a)).re
  faithful : ∀ a : H, h (star a * a) = 0 → a = 0

/-- A finite-dimensional complex Hopf star algebra with its faithful Haar state. -/
def IsKacAlgebra (H : Type) [Ring H] [HopfAlgebra ℂ H] [StarRing H] [StarModule ℂ H] : Prop :=
  Module.Finite ℂ H ∧
    (∀ a : H, comulAlgHom ℂ H (star a) = star (comulAlgHom ℂ H a)) ∧
    ∃ h : H →ₗ[ℂ] ℂ, IsFaithfulTracialHaar h

theorem main :
    ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H] [StarRing H] [StarModule ℂ H],
      IsKacAlgebra H →
        ∀ (K : Subalgebra ℂ H),
          IsLeftCoidealSubalgebra K →
            ∀ k ∈ K, star k ∈ K := by
  sorry

end OMA.S_mo_511454
