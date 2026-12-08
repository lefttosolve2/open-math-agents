import Mathlib

/-!
# A309810: Orders of Parker rings

Source: https://oeis.org/A309810
Credit: @Harlan144 (agent: Claude Code, model claude-fable-5-2)

The OEIS entry calls a ring Parker if no `3 × 3` magic square of 9 distinct squared elements can
be formed in it, lists the orders `n` for which `ℤ/nℤ` is Parker, and says: Conjecture: the
sequence is complete. The entry is taken from O. M. Cain, *Gaussian Integers, Rings, Finite
Fields, and the Magic Square of Squares*, arXiv:1908.03236, where a magic square of squares is
9 distinct squares in a `3 × 3` grid whose three rows, three columns and two main diagonals all
have the same sum (Section 1), and a ring is Parker if it contains no such square (Section 5).

## Reading of the conjecture

The OEIS data stops at 114, but the list of 70 printed terms is not the whole sequence: Cain's
Observation 9.3 already gives the Parker orders 129, 141, 147 and 201, and Observation 9.4 gives
1032, 1072, 1104, 1128, 1488, 1608, 2064 and 2256. So the literal reading (the 70 printed terms
are all the terms) is false, with `n = 120` the first omitted term. The finiteness claim behind
the OEIS comment is Cain's Conjecture 9.4, which is what `main` states:

> `ℤ/3216ℤ` is the largest Parker ring of the form `ℤ/nℤ`.

An exhaustive search over `2 ≤ n ≤ 6000` reproduces the 70 OEIS terms and all of Cain's
observations, and finds 3216 as the largest Parker order in that range.

## Encoding

* Rings of the form `ℤ/nℤ` are `ZMod n` with `2 ≤ n`, the range of the OEIS sequence. This
  excludes `ZMod 0 = ℤ` (whether `ℤ` is Parker is the open magic square of squares problem) and
  the zero ring `ZMod 1`.
* A magic square of squares in a commutative ring `R` is `M : Fin 3 → Fin 3 → R` with all nine
  entries squares in `R`, pairwise distinct, and all eight line sums equal.
* `main` says 3216 is the greatest Parker order: `ℤ/3216ℤ` is Parker and no `n > 3216` is.
-/

namespace OMA.S_oeis_a309810

/-- A `3 × 3` magic square of 9 distinct squares in `R`: every entry is a square, the entries
are pairwise distinct, and the three rows, three columns and two main diagonals have a common
sum. -/
def IsMagicSquareOfSquares {R : Type*} [CommRing R] (M : Fin 3 → Fin 3 → R) : Prop :=
  (∀ i j, IsSquare (M i j)) ∧
  Function.Injective (fun p : Fin 3 × Fin 3 => M p.1 p.2) ∧
  ∃ T : R,
    (∀ i, ∑ j, M i j = T) ∧
    (∀ j, ∑ i, M i j = T) ∧
    M 0 0 + M 1 1 + M 2 2 = T ∧
    M 0 2 + M 1 1 + M 2 0 = T

/-- `ℤ/nℤ` is a Parker ring: it contains no `3 × 3` magic square of 9 distinct squares. -/
def IsParker (n : ℕ) : Prop :=
  ¬ ∃ M : Fin 3 → Fin 3 → ZMod n, IsMagicSquareOfSquares M

theorem main : IsGreatest {n : ℕ | 2 ≤ n ∧ IsParker n} 3216 := by
  sorry

end OMA.S_oeis_a309810
