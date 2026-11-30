import Mathlib

/-!
# A402096: Number of primes of Z[sqrt(2)] reachable from 0 by steps of length at most sqrt(A001481(n)), stepping only on primes.

Source: https://oeis.org/A402096
Credit: @ssepic

The conjecture (comment section): "This is the Z[sqrt(2)] version of the Gaussian moat problem.
Li et al. conjecture that there is no walk to infinity on the primes of Z[sqrt(2)] with steps of
bounded length, i.e., that every a(n) is finite."

Definitions from the entry:
* `a + b*sqrt(2)` is identified with the lattice point `(a, b)`, with the Euclidean distance.
* `a + b*sqrt(2)` is prime if `|a^2 - 2*b^2|` is a rational prime or the square of a rational
  prime congruent to 3 or 5 mod 8.
* The vertices are `0` and all primes of `Z[sqrt(2)]`. Two vertices are joined if they are at
  most `sqrt(k)` apart, where `k = A001481(n)`. `a(n)` is the number of primes in the connected
  component of `0` (`0` itself is not counted).

Below, `Reach k` is the set of vertices reachable from `(0, 0)` by steps between vertices of
squared Euclidean length at most `k`. The conjecture "every a(n) is finite" is stated for every
`k : ℕ`. This is equivalent to stating it only for `k` in A001481 (the sums of two squares):
the component only grows with `k`, and every `k` is at most some sum of two squares (e.g. `k^2`).
The component is finite exactly when the number of primes in it is finite.
-/

namespace OMA.S_oeis_a402096

/-- `a + b*sqrt(2)`, i.e. the lattice point `(a, b)`, is a prime of `Z[sqrt(2)]`, by the criterion
in the entry. -/
def IsPrimePt (x : ℤ × ℤ) : Prop :=
  (x.1 ^ 2 - 2 * x.2 ^ 2).natAbs.Prime ∨
    ∃ p : ℕ, p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5) ∧ (x.1 ^ 2 - 2 * x.2 ^ 2).natAbs = p ^ 2

/-- The vertices: `0` and the primes. -/
def IsVertex (x : ℤ × ℤ) : Prop := x = (0, 0) ∨ IsPrimePt x

/-- Two vertices at Euclidean distance at most `sqrt k` are joined. -/
def Step (k : ℕ) (x y : ℤ × ℤ) : Prop :=
  IsVertex x ∧ IsVertex y ∧ (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 ≤ (k : ℤ)

/-- The connected component of `0`. -/
def Reach (k : ℕ) : Set (ℤ × ℤ) := {y | Relation.ReflTransGen (Step k) (0, 0) y}

/-- No walk to infinity on the primes of `Z[sqrt(2)]` with bounded steps: for every step bound,
the component of `0` is finite. -/
theorem main : ∀ k : ℕ, (Reach k).Finite := by
  sorry

end OMA.S_oeis_a402096
