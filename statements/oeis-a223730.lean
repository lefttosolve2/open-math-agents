import Mathlib

/-!
# A223730: primitive representations as sums of three nonzero squares

Source: https://oeis.org/A223730
Credit: @trnorga

`a(n)` (OEIS A223730) is the number of representations of `n` as `x^2 + y^2 + z^2` with
`0 < x <= y <= z` and `gcd(x, y, z) = 1`, i.e. the number of primitive representations of `n`
as a sum of three nonzero squares, counted up to permutation of the summands. For instance
`a(3) = 1` (from `1 + 1 + 1`), `a(27) = 1` (from `1 + 1 + 25`, while `9 + 9 + 9` is not
primitive) and `a(12) = 0` (the only representation `4 + 4 + 4` has gcd `2`).

Halter-Koch, Acta Arith. 42 (1982), Korollar 1 (b), shows for `n` not congruent to `0`, `4` or
`7` modulo `8` that `n` has no such representation exactly when `n` lies in the set

  `T = {1, 2, 5, 10, 13, 25, 37, 58, 85, 130, ...}`,

whose eleventh member is only known to be at least `5 * 10^10`, if it exists at all. The entry
states the conjecture that no eleventh member exists, which turns the corollary into the
biconditional

  `a(n) = 0` if and only if `n` is `0`, `4` or `7` mod `8`, or `n` is one of the ten values in `T`.

`main` is exactly that biconditional: the forward direction is the conjecture that `T` is
complete, and the backward direction is Halter-Koch's criterion for the ten exceptional values
together with the classical three-square theorem for `n` congruent to `0`, `4` or `7` mod `8`
(those `n` are not a sum of three squares at all, hence have no primitive representation).

Checked: `a` reproduces all 10,000 terms of the b-file `b223730.txt` exactly, and the
biconditional of `main` holds for every `1 <= n <= 10000`, of which 3,760 have `a(n) = 0`.
-/

namespace OMA.S_oeis_a223730

/-- The ten numbers `n`, not of the form `0`, `4` or `7` mod `8`, that are known to have no
primitive representation as a sum of three nonzero squares. -/
def T : Finset ℕ := {1, 2, 5, 10, 13, 25, 37, 58, 85, 130}

/-- OEIS A223730: the number of primitive representations of `n` as a sum of three nonzero
squares, counted up to permutation of the summands. -/
def a (n : ℕ) : ℕ :=
  (((Finset.Icc 1 n).product ((Finset.Icc 1 n).product (Finset.Icc 1 n))).filter
    fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧
      Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1).card

/-- The conjecture of OEIS A223730: `n` fails to be a primitive sum of three nonzero squares
exactly when `n` is `0`, `4` or `7` mod `8`, or `n` is one of the ten exceptional values `T`. -/
theorem main : ∀ n : ℕ, 0 < n →
    (a n = 0 ↔ n % 8 = 0 ∨ n % 8 = 4 ∨ n % 8 = 7 ∨ n ∈ T) := by
  sorry

end OMA.S_oeis_a223730
