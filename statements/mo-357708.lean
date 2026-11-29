import Mathlib

/-!
# Uniqueness of a Euclidean Jordan inner product on a direct product
Source: https://mathoverflow.net/questions/357708
Credit: @jaredwilder

READING CHOICES:
- Euclidean Jordan means a finite-dimensional real vector space with
  a commutative bilinear Jordan product and a positive-definite symmetric
  bilinear inner product associative with the Jordan product.
- Mathlib has IsCommJordan for multiplicative magmas, but no bundled
  Euclidean Jordan algebra; the unbundled predicates below express its laws.
- Simple means the only product-stable real linear subspaces (Jordan ideals)
  are zero and the whole space.
- The product Jordan multiplication is componentwise.
- The question asks whether there is only one compatible Euclidean inner
  product on the product; it does not require the resulting inner product
  to extend the original inner products on the factors.
- The given Euclidean structures on each factor are included as hypotheses,
  but no fixed normalization is imposed on a new product inner product.
- The source comments explicitly warn that positive rescaling produces
  nonuniqueness without a factor-extension or normalization requirement.
-/

namespace OMA.S_mo_357708

def IsJordanProduct {V : Type} [AddCommGroup V] [Module ℝ V]
    (mul : V → V → V) : Prop :=
  (∀ x y, mul x y = mul y x) ∧
  (∀ x y z, mul (x+y) z = mul x z + mul y z) ∧
  (∀ c : ℝ, ∀ x y, mul (c • x) y = c • mul x y) ∧
  (∀ x y, mul (mul x x) (mul x y) = mul x (mul (mul x x) y))

def IsEuclideanJordanInner {V : Type} [AddCommGroup V] [Module ℝ V]
    (mul : V → V → V) (inner : V → V → ℝ) : Prop :=
  (∀ x y, inner x y = inner y x) ∧
  (∀ x y z, inner (x+y) z = inner x z + inner y z) ∧
  (∀ c : ℝ, ∀ x y, inner (c • x) y = c * inner x y) ∧
  (∀ x, 0 ≤ inner x x) ∧
  (∀ x, inner x x = 0 → x = 0) ∧
  (∀ x y z, inner (mul x y) z = inner x (mul y z))

def IsSimpleJordan {V : Type} [AddCommGroup V] [Module ℝ V]
    (mul : V → V → V) : Prop :=
  ∀ S : Submodule ℝ V,
    (∀ x ∈ S, ∀ y : V, mul x y ∈ S) → S = ⊥ ∨ S = ⊤

def productMul {A B : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B]
    (mulA : A → A → A) (mulB : B → B → B) :
    (A × B) → (A × B) → (A × B) :=
  fun x y => (mulA x.1 y.1, mulB x.2 y.2)

/-- Unqualified uniqueness of the compatible Euclidean inner product for
the componentwise product of two simple Euclidean Jordan algebras. -/
theorem main :
    ∀ (A B : Type)
      [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
      [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
      (mulA : A → A → A) (mulB : B → B → B),
      IsJordanProduct mulA → IsJordanProduct mulB →
      IsSimpleJordan mulA → IsSimpleJordan mulB →
      (∃ IA : A → A → ℝ, IsEuclideanJordanInner mulA IA) →
      (∃ IB : B → B → ℝ, IsEuclideanJordanInner mulB IB) →
      ∀ I J : (A × B) → (A × B) → ℝ,
        IsEuclideanJordanInner (productMul mulA mulB) I →
        IsEuclideanJordanInner (productMul mulA mulB) J →
        I = J := by
  sorry

end OMA.S_mo_357708
