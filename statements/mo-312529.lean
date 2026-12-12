import Mathlib

/-!
# How often do knot types share their Alexander polynomial?

Source: https://mathoverflow.net/questions/312529 (Josh Barnard)
Credit: @asternberg

Count distinct oriented tame knot types of crossing number at most n,
including the unknot. Use prime coordinates (Schubert): a knot type is
a finite multiset of oriented prime types. The normalized Alexander
polynomial, shifted to lowest exponent zero and evaluated at 1 with
positive sign, is the product of the prime polynomials. Crossing number
is subadditive under connected sum. In particular the theorem does not
require the crossing number additivity conjecture. The two distinguished
primes are 11n34 and 11n42 (Conway and Kinoshita–Terasaka).

We state the bounds uniformly in the prime table, including every
subadditive complexity with finite balls having those two primes at
cost at most 11. The classical knot facts identifying this data are
inputs, so no enumeration or diagram sampling model is needed.

For any m, let r(n) be the fraction in the n-ball whose polynomial
occurs there on at least (m+1)(m+2)/2 types. For m = 1 this already
requires two *other* types. Write A(n) for the size of the ball.
We bound both the loss of distinct values and the proportion of types
in collisions. We also bound the number of cutoffs with r below any
threshold. Since knot counts are at most exponential, for fixed m this
gives a positive lower bound on r outside a set of arbitrarily small
upper density (the bound depends on that density).
-/

namespace OMA.S_mo_312529
open Finset
noncomputable section

structure Table (P : Type) where
  cost : Multiset P → ℕ
  zero_cost : cost 0 = 0
  subadd : ∀ x y, cost (x+y) ≤ cost x + cost y
  ball : ℕ → Finset (Multiset P)
  mem : ∀ x n, x ∈ ball n ↔ cost x ≤ n
  delta : P → Polynomial ℤ
  a : P
  b : P
  distinct : a ≠ b
  cheapA : cost {a} ≤ 11
  cheapB : cost {b} ≤ 11
  unitA : delta a = 1
  unitB : delta b = 1

variable {P : Type} (T : Table P)
def alex (x : Multiset P) := (x.map T.delta).prod
def size (n : ℕ) := (T.ball n).card
def values (n : ℕ) := ((T.ball n).image (alex T)).card
def copies (n : ℕ) (x : Multiset P) :=
  ((T.ball n).filter fun y => alex T y = alex T x).card
def crowded (m n : ℕ) :=
  ((T.ball n).filter fun x => (m+1)*(m+2) ≤ 2 * copies T n x).card
def ratio (m n : ℕ) : ℝ := (crowded T m n : ℝ) / size T n
def rare (m N : ℕ) (b : ℝ) :=
  ((range N).filter fun i => ratio T m (i+11*m) ≤ Real.exp (-b)).card

theorem main : ∀ (P : Type) (T : Table P),
    (∀ n, values T (n+11) + size T n ≤ size T (n+11)) ∧
    (∀ m n, size T n ≤ crowded T m (n+11*m)) ∧
    ∀ m N,
      (∑ i ∈ range N, -Real.log (ratio T m (i+11*m))) ≤
        (11*m : ℕ) * Real.log (size T (N+11*m)) ∧
      ∀ b : ℝ, 0 < b → (rare T m N b : ℝ) * b ≤
        (11*m : ℕ) * Real.log (size T (N+11*m)) := by
  sorry

end
end OMA.S_mo_312529
