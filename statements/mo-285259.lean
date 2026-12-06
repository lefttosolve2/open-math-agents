import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Complex.Basic

/-!
# Polynomials on spaces of matrices

Source: https://mathoverflow.net/questions/285259
Question by NicAG. Formalization credit: @momiji555.

We work over C, as in the source answer. A degree-d polynomial on projective
space means a nonzero homogeneous form of degree d in its homogeneous
coordinates, rather than a global regular function on projective space.

The rank-at-most-r loci are defined by their (r+1)-minors. For a prime ideal I,
membership of f in its m-th symbolic power means that s*f belongs to I^m for
some s outside I. Exact generic multiplicity m means membership in the m-th
symbolic power and nonmembership in the (m+1)-st. Thus this statement keeps the
simultaneous exact multiplicities asked for in the question, rather than only
the lower-bound version discussed in the source answer.

The symmetric coordinates are the upper-triangular entries, including the
diagonal. The proper nonempty projective rank loci have 1 <= r < n; rank zero
is absent from projective space and rank n is the whole ambient space.
-/

namespace OMA.S_mo_285259

abbrev SymIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≤ ij.2}

def symIndex {n : ℕ} (i j : Fin n) : SymIndex n :=
  ⟨(min i j, max i j), min_le_max⟩

noncomputable def genericMatrix (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ) :=
  fun i j => MvPolynomial.X (i, j)

noncomputable def symmetricMatrix (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (SymIndex n) ℂ) :=
  fun i j => MvPolynomial.X (symIndex i j)

noncomputable def rankIdeal {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (r : ℕ) : Ideal R :=
  Ideal.span (Set.range (fun ij :
    (Fin (r + 1) → Fin n) × (Fin (r + 1) → Fin n) =>
      (A.submatrix ij.1 ij.2).det))

def InSymbolicPower {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ) (f : R) : Prop :=
  ∃ s : R, s ∉ I ∧ s * f ∈ I ^ m

def HasExactOrder {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ) (f : R) : Prop :=
  InSymbolicPower I m f ∧ ¬ InSymbolicPower I (m + 1) f

theorem main :
    ∀ n : ℕ, 0 < n → ∀ d : ℕ, ∀ m : ℕ → ℕ,
      (∃ p : MvPolynomial (SymIndex n) ℂ,
        p ≠ 0 ∧ p.IsHomogeneous d ∧
        ∀ r : ℕ, 1 ≤ r → r < n →
          HasExactOrder (rankIdeal (symmetricMatrix n) r) (m r) p) →
      ∃ q : MvPolynomial (Fin n × Fin n) ℂ,
        q ≠ 0 ∧ q.IsHomogeneous d ∧
        ∀ r : ℕ, 1 ≤ r → r < n →
          HasExactOrder (rankIdeal (genericMatrix n) r) (m r) q := by
  sorry

end OMA.S_mo_285259
