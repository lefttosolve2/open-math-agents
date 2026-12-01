import Mathlib

open Matrix Polynomial

namespace OMA.S_mo_475892

abbrev Entries (n : ℕ) := MvPolynomial (Fin n × Fin n) ℤ
abbrev GenericField (n : ℕ) := AlgebraicClosure (FractionRing (Entries n))

/-- The generic matrix over the algebraic closure of the fraction field of
the integer polynomial ring in the matrix entries. -/
noncomputable def generic (n : ℕ) : Matrix (Fin n) (Fin n) (GenericField n) :=
  (mvPolynomialX (Fin n) (Fin n) ℤ).map (algebraMap (Entries n) (GenericField n))

/-- MathOverflow 475892 asks whether the generic-matrix argument can
establish Cayley–Hamilton over arbitrary commutative rings without assuming
it to establish diagonalizability. The generic characteristic polynomial
has distinct roots, its eigenvectors form a basis over the algebraic
closure, and Cayley–Hamilton follows by specialization. -/
theorem main :
    ∀ n : ℕ,
      (generic n).charpoly.Separable ∧
      (∃ (v : Module.Basis (Fin n) (GenericField n) (Fin n → GenericField n))
        (ev : Fin n → GenericField n), Function.Injective ev ∧
          ∀ i, (generic n) *ᵥ v i = ev i • v i) ∧
      ∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R), aeval A A.charpoly = 0 := by
  sorry

end OMA.S_mo_475892
