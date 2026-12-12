import Mathlib

/-!
# Degrees of polynomial eigenmaps from a sphere to itself

Source: https://mathoverflow.net/questions/466499
Question by Willie Wong (MathOverflow, CC BY-SA). Formalization by @czm111111.

For every m and degree l the corresponding eigenvalue is l(l+m-1).
We use the homogeneous polynomial formulation of the question. Each of the
m+1 coordinates is harmonic in Euclidean space. The sum of their squares is
the l-th power of the squared radius, precisely the homogenized unit-sphere
condition. The map need not be full, as in the examples in the question.

We give a necessary and sufficient arithmetic condition on (m,l), and a
concrete degree-two example for m = 5. Each test is finite. The criterion
uses all positive mesh sizes and does not assert a finite stopping rule
when a map exists.
-/

noncomputable section

namespace OMA.S_mo_466499

open MvPolynomial
open scoped BigOperators

def lap {n : ℕ} {R : Type} [CommRing R] (p : MvPolynomial (Fin n) R) :=
  ∑ i : Fin n, pderiv i (pderiv i p)

def radius (n : ℕ) (R : Type) [CommRing R] : MvPolynomial (Fin n) R :=
  ∑ i, X i ^ 2

def Occurs (m l : ℕ) : Prop :=
  ∃ P : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ,
    (∀ i, (P i).IsHomogeneous l ∧ lap (P i) = 0) ∧
    ∑ i, (P i) ^ 2 = radius (m + 1) ℝ ^ l

/-- All monomials of degree l in n variables. -/
def powers (n l : ℕ) : Finset (Fin n →₀ ℕ) :=
  Finset.finsuppAntidiag Finset.univ l

/-- The extra coordinate none is the common scale of the output. -/
abbrev Index (n l : ℕ) := Option (Fin n × ↥(powers n l))

variable {n l : ℕ}

def col (i : Fin n) : Index n l → MvPolynomial (Fin n) ℤ
  | none => 0
  | some (j, d) => if j = i then monomial d.val 1 else 0

/-- Polynomial matrices for the norm equation and the scaled Laplace equations. -/
def entry (n l : ℕ) (r : Option (Fin n)) (a b : Index n l) : MvPolynomial (Fin n) ℤ :=
  match r with
  | none => (∑ i, col i a * col i b) -
      if a = none ∧ b = none then radius n ℤ ^ l else 0
  | some i => if a = none then lap (col i b) else 0

/-- Read off all possibly nonzero coefficients of each polynomial matrix. -/
def exps (n l : ℕ) (r : Option (Fin n)) : Finset (Fin n →₀ ℕ) :=
  Finset.univ.biUnion fun a => Finset.univ.biUnion fun b => (entry n l r a b).support

abbrev Row (n l : ℕ) := Σ r : Option (Fin n), ↥(exps n l r)

def table (n l : ℕ) (r : Row n l) (a b : Index n l) : ℤ :=
  coeff r.2.val (entry n l r.1 a b)

/-- A bounded integer search on the boundary of the cube of radius k.
The weight of each row controls the rounding error in that row. -/
def Pass {I J : Type} [Fintype I] (M : J → I → I → ℤ) (k : ℕ) : Prop :=
  ∃ z : I → ℤ, (∀ a, |z a| ≤ (k : ℤ)) ∧ (∃ a, z a = (k : ℤ)) ∧
    ∀ r, |∑ a, ∑ b, M r a b * (z a * z b)| ≤
      2 * (k : ℤ) * ∑ a, ∑ b, |M r a b|

theorem main :
    (∀ m l : ℕ, 1 ≤ m → (Occurs m l ↔ ∀ k : ℕ, 0 < k → Pass (table (m + 1) l) k)) ∧
    Occurs 5 2 := by
  sorry

end OMA.S_mo_466499

end
