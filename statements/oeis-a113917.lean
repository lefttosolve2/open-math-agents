import Mathlib

/-!
# A113917: maximal element of the base-n zero-split squaring image

Source: https://oeis.org/A113917
Credit: @gaudinfrederic

Definition (OEIS): define `f_b(x)` to be the set of base-`b` numbers
left after splitting `x^2` at its zero digits, and
`Image_b(S) = union_{x in S} ({x} union f_b(x))`; then `a(n)` is the
maximal element of `Image_n^inf({2})`, the closure of `{2}` under
repeated base-`n` zero-split squaring.

Conjecture (verbatim in the entry): "a(n) is finite for all n."

## Encoding

* `isChunk b x y`: `y` is one of the numbers produced when the base-`b`
  expansion of `x^2` is split at its zero digits - a maximal contiguous
  block of nonzero digits read in base `b`. `Nat.digits b` yields
  least-significant-digit-first expansions, and splitting commutes with
  reversal, so infixes are the same in either convention.
* `Reach b`: the numbers reachable from `2` by finite chains of
  `isChunk b` steps, i.e. the elements of `Image_b^inf({2})` (the seed
  `2` itself is reached by the trivial chain).
* `main`: `Reach b` is bounded above for every `b ≥ 2`, which is the
  content of "the maximal element is finite"; a bounded subset of `ℕ`
  is finite, matching the parallel statement for the cardinality in
  A113918.
-/

namespace OMA.S_oeis_a113917

/-- `y` is a base-`b` number obtained by splitting the base-`b`
expansion of `x^2` at its zero digits: `l` is a maximal contiguous
nonzero block of the digit list and `y` is `l` read in base `b`. -/
def isChunk (b x y : ℕ) : Prop :=
  ∃ l pre post : List ℕ, Nat.digits b (x ^ 2) = pre ++ l ++ post ∧
    l ≠ [] ∧ 0 ∉ l ∧ Nat.ofDigits b l = y ∧
    (∀ h : pre ≠ [], pre.getLast h = 0) ∧
    (∀ h : post ≠ [], post.head h = 0)

/-- The elements of `Image_b^inf({2})`: numbers reachable from `2` by
finite chains of base-`b` zero-split squaring steps. -/
def Reach (b : ℕ) : Set ℕ :=
  {y | ∃ l : List ℕ, List.Chain' (fun u v : ℕ => isChunk b u v) l ∧
    l.head? = some 2 ∧ l.getLast? = some y}

/-- The conjecture in A113917: for every base `b ≥ 2` the reachable set
is bounded above, so its maximal element `a(b)` is finite. -/
theorem main : ∀ b : ℕ, 2 ≤ b → BddAbove (Reach b) := by
  sorry

end OMA.S_oeis_a113917
