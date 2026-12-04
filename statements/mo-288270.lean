import Mathlib

/-!
# Atomic integer parts

Source: https://mathoverflow.net/questions/288270
Asked on MathOverflow (2017): "Are there atomic discrete ordered ring with euclidean
divisions besides ℤ?"

Setup of the source:
* `R` is an ordered ring (linearly ordered commutative domain).
* `|y| := max y (-y)` is the absolute value.
* `R` has Euclidean divisions if for every `x, y ∈ R` with `y ≠ 0`, there exist `q, r ∈ R`
  with `x = y * q + r` and `0 ≤ r < |y|`.
* `R` is discrete if `1 = min(R^{>0})`, i.e. `0 < (1 : R)` and `∀ x : R, 0 < x → 1 ≤ x`.
* `R` is atomic if every nonzero non-unit element is a finite product of irreducibles.
* "besides ℤ" means `R` is not ring-isomorphic to `ℤ`.
-/

namespace OMA.S_mo_288270

/-- An ordered ring `R` is discrete if `1` is the least positive element (`1 = min(R^{>0})`). -/
def IsDiscreteOrderedRing (R : Type*) [Ring R] [LinearOrder R] : Prop :=
  (0 : R) < 1 ∧ ∀ x : R, 0 < x → 1 ≤ x

/-- An ordered ring `R` has Euclidean divisions if every `(x, y)` with `y ≠ 0` admits
`(q, r)` with `x = y * q + r` and `0 ≤ r < max y (-y)`. -/
def HasEuclideanDivision (R : Type*) [Ring R] [LinearOrder R] : Prop :=
  ∀ x y : R, y ≠ 0 → ∃ q r : R, x = y * q + r ∧ 0 ≤ r ∧ r < max y (-y)

/-- A ring `R` is atomic if every nonzero non-unit element is a product of irreducibles. -/
def IsAtomicRing (R : Type*) [CommRing R] : Prop :=
  ∀ x : R, x ≠ 0 → ¬ IsUnit x → ∃ l : List R, (∀ p ∈ l, Irreducible p) ∧ l.prod = x

/-- Question of the source: Are there atomic discrete ordered rings with Euclidean divisions
besides `ℤ`? -/
theorem main : ∃ (R : Type) (_ : CommRing R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R),
    IsDiscreteOrderedRing R ∧ HasEuclideanDivision R ∧ IsAtomicRing R ∧ IsEmpty (R ≃+* ℤ) := by
  sorry

end OMA.S_mo_288270
