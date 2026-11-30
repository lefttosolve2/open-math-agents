import Mathlib

/-!
# A305392: First differences of A140100.

Source: https://oeis.org/A305392 (OEIS Foundation, CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The sequences `X = A140100` and `Y = A140101` are defined in those entries by: start with
`Y(0) = 0, X(1) = 1, Y(1) = 2`; for `n > 1`, choose least positive integers `Y(n) > X(n)` such that
neither `Y(n)` nor `X(n)` appear in `{Y(k), 1 <= k < n}` or `{X(k), 1 <= k < n}` and such that
`Y(n) - X(n)` does not appear in `{Y(k) - X(k), 1 <= k < n}` or `{Y(k) + X(k), 1 <= k < n}`.
A140102 is `Y - X` and A140103 is `Y + X`.

The entry records:

  Let x be the tribonacci word x = A092782 = 1,2,1,3,1,2,1,1,... Consider the morphism delta:
  1 -> 2212121212121, 2 -> 22121212121, 3 -> 2212121. Conjecture: (a(n)) = 212121 delta(x).
  (Michel Dekking, Mar 16 2019)

What is stated here is that conjecture: the sequence `a(n) = A140100(n+1) - A140100(n)`, `n >= 1`,
is the word `212121` followed by the image `delta(x)` of the tribonacci word.

Reading of the source.
* Least pair: `X(n)` is taken as small as possible and then `Y(n)` as small as possible (the
  lexicographic minimum). This reproduces the data `X = 1, 3, 4, 6, 7, 9, 10, 12, ...` and
  `Y = 0, 2, 5, 8, 11, 13, 16, 19, ...` of A140100 and A140101.
* The statement is made for every pair of sequences obeying the rule (the rule determines them),
  so no existence claim is hidden in a definition. `X 0` is not part of the data and is unused.
* The tribonacci word is `x = A092782 = 1, 2, 1, 3, 1, 2, 1, 1, ...`, the fixed point of
  `1 -> 12, 2 -> 13, 3 -> 1`; here `trib i` is its letter number `i + 1`.
* Equality of infinite words is expressed through prefixes: for every `k`, the finite word made of
  the prefix followed by `delta` of the first `k` letters of `x` agrees letter by letter with the
  first differences `a(1), a(2), ...`. These finite words exhaust the infinite word as `k` grows.
* The same entry notes (N. J. A. Sloane, Jul 22 2019) that these conjectures are now theorems, see the
  paper of Dekking, Shallit and Sloane; this file states the claim, it does not assume it.
* Control: the greedy rule was simulated for 400 terms and agrees with the statement throughout.
-/

namespace OMA.S_oeis_a305392

/-- `(x, y)` is admissible at stage `n`: positive, `x < y`, neither value used before, and the
difference `y - x` equal to no earlier difference `Y k - X k` and no earlier sum `Y k + X k`. -/
def Admissible (X Y : ℕ → ℕ) (n x y : ℕ) : Prop :=
  0 < x ∧ x < y ∧ ∀ k : ℕ, 1 ≤ k → k < n →
    x ≠ X k ∧ x ≠ Y k ∧ y ≠ X k ∧ y ≠ Y k ∧ y - x ≠ Y k - X k ∧ y - x ≠ Y k + X k

/-- The greedy rule of A140100 / A140101: `Y 0 = 0`, `X 1 = 1`, `Y 1 = 2`, and for `n > 1` the pair
`(X n, Y n)` is the least admissible pair (least `X n`, then least `Y n`). -/
def IsGreedy (X Y : ℕ → ℕ) : Prop :=
  Y 0 = 0 ∧ X 1 = 1 ∧ Y 1 = 2 ∧ ∀ n : ℕ, 2 ≤ n →
    Admissible X Y n (X n) (Y n) ∧
      ∀ x y : ℕ, Admissible X Y n x y → X n < x ∨ (X n = x ∧ Y n ≤ y)

/-- The tribonacci morphism `1 -> 12, 2 -> 13, 3 -> 1`. -/
def morph : ℕ → List ℕ
  | 1 => [1, 2]
  | 2 => [1, 3]
  | 3 => [1]
  | _ => []

/-- The ternary tribonacci word `1, 2, 1, 3, 1, 2, 1, 1, ...` (A092782), indexed from `0`: letter `i`
of the `i`-th iterate of the morphism applied to the word `1` (the iterates are prefixes of one
another and the `i`-th has more than `i` letters). -/
def trib (i : ℕ) : ℕ := ((fun l : List ℕ => l.flatMap morph)^[i] [1]).getD i 0

/-- The morphism `delta` of the entry. -/
def delta : ℕ → List ℕ
  | 1 => [2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1]
  | 2 => [2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1]
  | 3 => [2, 2, 1, 2, 1, 2, 1]
  | _ => []

/-- The prefix word followed by `delta` applied to the first `k` letters of the tribonacci word. -/
def prefixWord (k : ℕ) : List ℕ := [2, 1, 2, 1, 2, 1] ++ (List.range k).flatMap fun i => delta (trib i)

/-- First differences of `X` spell `212121 δ(x)`. -/
theorem main : ∀ X Y : ℕ → ℕ, IsGreedy X Y → ∀ k i : ℕ, i < (prefixWord k).length →
    X (i + 2) = X (i + 1) + (prefixWord k).getD i 0 := by
  sorry

end OMA.S_oeis_a305392
