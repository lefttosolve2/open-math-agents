import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Does singularity confinement imply a fixed pattern of irreducible factors?

Source: https://mathoverflow.net/questions/324714

We use the scalar recurrences allowed in the question, over an algebraically closed field `K`.
The order `n` is positive and arbitrary in the existential statement. The first `n` terms of `x`
are the independent initial coordinates. Thus `x n` is the first new term. A term is defined at an initial point if it has
a polynomial fraction representative whose denominator is nonzero there. This allows cancellation
in the rational functions obtained by iteration.

The Laurent ring consists of finite sums of monomials with integer exponent vectors. Its fraction
field is the rational function field, since multiplying a Laurent polynomial by a monomial
clears its negative exponents. Laurentification uses one rational function of a positive number
`ell` of variables. The term `x (n + k)` uses the block beginning at `k * ell` in a sequence of
pairwise relatively prime irreducible Laurent polynomials. All indices are zero-based.
-/

namespace OMA.S_mo_324714

noncomputable section

variable {K : Type} [Field K]

/-- Laurent polynomials in the `n` initial coordinates. -/
abbrev LaurentRing (K : Type) [Field K] (n : ℕ) := AddMonoidAlgebra K (Fin n →₀ ℤ)

/-- Rational functions in the `n` initial coordinates. -/
abbrev RationalField (K : Type) [Field K] (n : ℕ) := FractionRing (LaurentRing K n)

/-- The initial coordinates in the rational function field. -/
def coordinate {n : ℕ} (i : Fin n) : RationalField K n :=
  algebraMap (LaurentRing K n) (RationalField K n) (AddMonoidAlgebra.single (Finsupp.single i 1) 1)

/-- Regularity at an initial point is witnessed by a representative with a nonvanishing
ordinary polynomial denominator. -/
def RegularAt {n : ℕ} (f : RationalField K n) (a : Fin n → K) : Prop :=
  ∃ p q : MvPolynomial (Fin n) K,
    MvPolynomial.eval a q ≠ 0 ∧
      f = MvPolynomial.aeval coordinate p / MvPolynomial.aeval coordinate q

/-- The iterates of a single rational recurrence, with its denominator nonzero as a rational
function at each step. -/
def IsRecurrence {n : ℕ} (p q : MvPolynomial (Fin n) K) (x : ℕ → RationalField K n) : Prop :=
  (∀ i : Fin n, x i = coordinate i) ∧
    ∀ k : ℕ, let e := MvPolynomial.aeval (fun i : Fin n => x (k + i))
      e q ≠ 0 ∧ x (n + k) = e p / e q

/-- Every singular point of the first new term admits a later regular term. -/
def HasConfinement {n : ℕ} (x : ℕ → RationalField K n) : Prop :=
  ∀ a : Fin n → K, ¬ RegularAt (x n) a →
    ∃ k : ℕ, 0 < k ∧ RegularAt (x (n + k)) a

/-- A fixed rational function evaluated on successive blocks of Laurent polynomials gives
all sufficiently late terms. -/
def HasLaurentification {n : ℕ} (x : ℕ → RationalField K n) : Prop :=
  ∃ (ell N : ℕ) (p q : MvPolynomial (Fin ell) K) (y : ℕ → LaurentRing K n),
    0 < ell ∧ (∀ j, Irreducible (y j)) ∧ Pairwise (fun i j => IsRelPrime (y i) (y j)) ∧
      ∀ k ≥ N, let e := MvPolynomial.aeval (fun j : Fin ell =>
          algebraMap (LaurentRing K n) (RationalField K n) (y (k * ell + j)))
        e q ≠ 0 ∧ x (n + k) = e p / e q

/-- There exists a rational recurrence with singularity confinement and no Laurentification. -/
theorem main :
    ∃ (K : Type) (field : Field K), letI := field
      IsAlgClosed K ∧ ∃ n : ℕ, 0 < n ∧
        ∃ (p q : MvPolynomial (Fin n) K) (x : ℕ → RationalField K n),
          IsRecurrence p q x ∧ HasConfinement x ∧ ¬ HasLaurentification x := by sorry

end

end OMA.S_mo_324714
