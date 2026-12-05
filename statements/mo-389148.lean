import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Real.Basic

/-!
# Degree of polynomials describing projection of algebraic set

Source: https://mathoverflow.net/questions/389148
Question by BGJ (MathOverflow, CC BY-SA).
Formalization credit: @momiji555

We ask for a uniform bound on the total degrees of polynomials in a
quantifier-free description of the real projection. As usual, the ambient
dimension is a parameter of the bound. For fixed dimension and maximum input
degree, the bound is independent of the coefficients and number of equations.
The defining family is finite, as is standard for an affine algebraic set.

The finite syntax below spells out a semialgebraic description: polynomial
equalities and strict inequalities, closed under Boolean operations. There is
no bound on the number of atoms. This is the existence-of-a-degree-bound
question in the post, without specifying an optimal bound or an algorithm.
-/

namespace OMA.S_mo_389148

/-- Finite quantifier-free formulas in `n` real coordinates. -/
inductive Formula (n : ℕ) where
  | eqZero : MvPolynomial (Fin n) ℝ → Formula n
  | positive : MvPolynomial (Fin n) ℝ → Formula n
  | neg : Formula n → Formula n
  | conj : Formula n → Formula n → Formula n
  | disj : Formula n → Formula n → Formula n

/-- Maximum total degree of all polynomial atoms in a formula. -/
noncomputable def Formula.degree {n : ℕ} : Formula n → ℕ
  | .eqZero p => p.totalDegree
  | .positive p => p.totalDegree
  | .neg φ => φ.degree
  | .conj φ ψ => max φ.degree ψ.degree
  | .disj φ ψ => max φ.degree ψ.degree

/-- Interpretation over the real numbers. -/
noncomputable def Formula.Holds {n : ℕ} : Formula n → (Fin n → ℝ) → Prop
  | .eqZero p, x => MvPolynomial.eval x p = 0
  | .positive p, x => 0 < MvPolynomial.eval x p
  | .neg φ, x => ¬ φ.Holds x
  | .conj φ ψ, x => φ.Holds x ∧ ψ.Holds x
  | .disj φ ψ, x => φ.Holds x ∨ ψ.Holds x

/-- Append the coordinate which is deleted by the projection. -/
def appendCoordinate {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : Fin (n + 1) → ℝ :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else t

/-- The projection has a description with uniformly bounded polynomial degrees. -/
theorem main :
    ∀ (n d : ℕ), ∃ D : ℕ,
      ∀ (r : ℕ) (f : Fin r → MvPolynomial (Fin (n + 1)) ℝ),
        (∀ i, (f i).totalDegree ≤ d) →
        ∃ φ : Formula n, φ.degree ≤ D ∧
          ∀ x : Fin n → ℝ,
            φ.Holds x ↔ ∃ t : ℝ, ∀ i : Fin r,
              MvPolynomial.eval (appendCoordinate x t) (f i) = 0 := by
  sorry

end OMA.S_mo_389148
