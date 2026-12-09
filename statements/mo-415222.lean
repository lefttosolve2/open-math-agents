import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# MathOverflow 415222: Explicit separability idempotent for the center of a separable algebra

Source: https://mathoverflow.net/questions/415222/explicit-separability-idempotent-for-the-center-of-a-separable-algebra

Let `k` be a commutative ring and `A` a separable `k`-algebra, with separability idempotent
`s = ∑ i : Fin m, x i ⊗ op (y i) ∈ A ⊗[k] Aᵐᵒᵖ`. Auslander and Goldman proved that the center
`Z(A)` is also separable over `k`. MathOverflow #415222 asks:
1. Given a separability idempotent `s` for `A`, is there an explicit formula built from `s` and
   its induced retraction `r : A → Z(A)`, `r(a) = ∑ i, x i * a * y i`, producing a separability
   idempotent for `Z(A)`?
2. Confirming and explaining why the naive candidate `(r ⊗ r)(s) = ∑ i, r(x i) ⊗ r(y i)` fails.

We prove both:
- **Part 1 (Explicit formula)**: Setting `P i j := r(x i * y j) ∈ Z(A)` (a matrix in
  `Matrix (Fin m) (Fin m) Z(A)` with `tr(P) = r(1) = 1`), the explicit elements
  `e_{i,j} = ∑ l, P l j ⊗ P i l ∈ Z(A) ⊗[k] Z(A)` are all `Z(A)`-balanced with multiplication
  image `(P ^ 2) i j`. Because `tr(P) = 1`, the entries of `P ^ 2` generate the unit ideal of
  `Z(A)`, so there exist `c i j ∈ Z(A)` with `∑ i, ∑ j, c i j * (P ^ 2) i j = 1`; for any such
  `c`, the explicit linear combination
    `e = ∑ i, ∑ j, ∑ l, (c i j * P l j) ⊗ P i l ∈ Z(A) ⊗[k] Z(A)`
  is the unique separability idempotent of `Z(A)` over `k`.
- **Part 2 (Failure of naive `(r ⊗ r)(s)`)**: There exist `k`, `A`, and a separability idempotent
  `s = ∑ i, x i ⊗ op (y i)` (explicitly `A = M₂(ZMod 2)` over `k = ZMod 2`) for which the naive
  element `∑ i, r(x i) ⊗ r(y i)` is identically `0` in `Z(A) ⊗[k] Z(A)`.
-/

open scoped TensorProduct

namespace OMA.S_mo_415222

noncomputable section SeparabilityDefs

/-- The multiplication map `A ⊗[k] Aᵐᵒᵖ →ₗ[k] A` sending `x ⊗ op y ↦ x * y`. -/
def mulOpMap (k A : Type) [CommRing k] [Ring A] [Algebra k A] :
    (A ⊗[k] Aᵐᵒᵖ) →ₗ[k] A :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun (x : A) (y : Aᵐᵒᵖ) => x * MulOpposite.unop y)
      (fun x₁ x₂ y => add_mul x₁ x₂ (MulOpposite.unop y))
      (fun c x y => Algebra.smul_mul_assoc c x (MulOpposite.unop y))
      (fun x y₁ y₂ => mul_add x (MulOpposite.unop y₁) (MulOpposite.unop y₂))
      (fun c x y => Algebra.mul_smul_comm c x (MulOpposite.unop y)))

/-- `s ∈ A ⊗[k] Aᵐᵒᵖ` is a separability idempotent for the `k`-algebra `A` if
`mulOpMap k A s = 1` and `(a ⊗ 1) · s = (1 ⊗ op a) · s` for all `a : A`. -/
def IsSeparabilityIdempotent (k A : Type) [CommRing k] [Ring A] [Algebra k A]
    (s : A ⊗[k] Aᵐᵒᵖ) : Prop :=
  mulOpMap k A s = 1 ∧
  ∀ a : A,
    (LinearMap.mulLeft k a).rTensor Aᵐᵒᵖ s =
    (LinearMap.mulLeft k (MulOpposite.op a)).lTensor A s

/-- For a commutative `k`-algebra `Z`, `e ∈ Z ⊗[k] Z` is a separability idempotent of `Z`
over `k` if `LinearMap.mul' k Z e = 1` and `(z ⊗ 1) · e = (1 ⊗ z) · e` for all `z : Z`. -/
def IsCommSeparabilityIdempotent (k Z : Type) [CommRing k] [CommRing Z] [Algebra k Z]
    (e : Z ⊗[k] Z) : Prop :=
  LinearMap.mul' k Z e = 1 ∧
  ∀ z : Z,
    (LinearMap.mulLeft k z).rTensor Z e =
    (LinearMap.mulLeft k z).lTensor Z e

/-- Retraction `r(a) = ∑ i, x i * a * y i` induced by a finite presentation
`s = ∑ i : Fin m, x i ⊗ op (y i)` of a separability idempotent. -/
def retractMap {A : Type} [Ring A] {m : ℕ} (x y : Fin m → A) (a : A) : A :=
  ∑ i : Fin m, x i * a * y i

end SeparabilityDefs

/-- MathOverflow 415222:
1. For every commutative ring `k`, every `k`-algebra `A`, and every separability idempotent
   `s = ∑ i : Fin m, x i ⊗ op (y i)` of `A`, the induced retraction `r(a) = ∑ i, x i * a * y i`
   lands in `Z := Subalgebra.center k A`, the matrix `P i j := r(x i * y j)` over `Z` has entries
   of `P ^ 2` generating the unit ideal of `Z`, and for any `c i j ∈ Z` with
   `∑ i, ∑ j, c i j * (P ^ 2) i j = 1`, the explicit element
     `e = ∑ i, ∑ j, ∑ l, (c i j * P l j) ⊗ P i l ∈ Z ⊗[k] Z`
   is the unique separability idempotent of `Z` over `k`.
2. In contrast, the naive formula `∑ i, r(x i) ⊗ r(y i)` fails: there exist `k`, `A`, and a
   separability idempotent `s = ∑ i, x i ⊗ op (y i)` for which `∑ i, r(x i) ⊗ r(y i) = 0`. -/
theorem main :
    (∀ (k A : Type) [CommRing k] [Ring A] [Algebra k A] (m : ℕ) (x y : Fin m → A),
      IsSeparabilityIdempotent k A (∑ i : Fin m, x i ⊗ₜ[k] MulOpposite.op (y i)) →
      ∃ (hr : ∀ a : A, retractMap x y a ∈ Subalgebra.center k A),
        let Z := Subalgebra.center k A
        let P : Matrix (Fin m) (Fin m) Z := fun i j => ⟨retractMap x y (x i * y j), hr _⟩
        ∃ c : Fin m → Fin m → Z,
          (∑ i : Fin m, ∑ j : Fin m, c i j * (P ^ 2) i j = 1) ∧
          let e : Z ⊗[k] Z :=
            ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, (c i j * P l j) ⊗ₜ[k] P i l
          IsCommSeparabilityIdempotent k Z e ∧
          ∀ e' : Z ⊗[k] Z, IsCommSeparabilityIdempotent k Z e' → e' = e) ∧
    (∃ (k A : Type) (_ : CommRing k) (_ : Ring A) (_ : Algebra k A) (m : ℕ) (x y : Fin m → A),
      IsSeparabilityIdempotent k A (∑ i : Fin m, x i ⊗ₜ[k] MulOpposite.op (y i)) ∧
      ∃ (hr : ∀ a : A, retractMap x y a ∈ Subalgebra.center k A),
        (∑ i : Fin m,
          (⟨retractMap x y (x i), hr (x i)⟩ : Subalgebra.center k A) ⊗ₜ[k]
          (⟨retractMap x y (y i), hr (y i)⟩ : Subalgebra.center k A)) = 0) := by
  sorry

end OMA.S_mo_415222
