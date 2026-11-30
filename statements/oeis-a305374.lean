import Mathlib

/-!
# A305374: First differences of A140101.

Source: https://oeis.org/A305374 (OEIS Foundation, CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The sequences `X = A140100` and `Y = A140101` are defined in those entries by: start with
`Y(0) = 0, X(1) = 1, Y(1) = 2`; for `n > 1`, choose least positive integers `Y(n) > X(n)` such that
neither `Y(n)` nor `X(n)` appear in `{Y(k), 1 <= k < n}` or `{X(k), 1 <= k < n}` and such that
`Y(n) - X(n)` does not appear in `{Y(k) - X(k), 1 <= k < n}` or `{Y(k) + X(k), 1 <= k < n}`.
A140102 is `Y - X` and A140103 is `Y + X`.

The entry records:

  Conjecture: This sequence is 2.TTW(3,3,2) where TTW is the ternary tribonacci word defined in
  A080843, or equally it is THETA(3,3,2), where THETA is defined in A275925.
  (N. J. A. Sloane, Mar 19 2019)

What is stated here is that conjecture: `a(n) = A140101(n+1) - A140101(n)` (offset 0) is the
letter 2 followed by the tribonacci word with letters renamed `3, 3, 2`.

Reading of the source.
* Least pair: `X(n)` is taken as small as possible and then `Y(n)` as small as possible (the
  lexicographic minimum). This reproduces the data `X = 1, 3, 4, 6, 7, 9, 10, 12, ...` and
  `Y = 0, 2, 5, 8, 11, 13, 16, 19, ...` of A140100 and A140101.
* The statement is made for every pair of sequences obeying the rule (the rule determines them),
  so no existence claim is hidden in a definition. `X 0` is not part of the data and is unused.
* The tribonacci word is `x = A092782 = 1, 2, 1, 3, 1, 2, 1, 1, ...`, the fixed point of
  `1 -> 12, 2 -> 13, 3 -> 1`; here `trib i` is its letter number `i + 1`.
* `TTW(a,b,c)` is the tribonacci word A080843 on `0, 1, 2` with `0 -> a, 1 -> b, 2 -> c`. In the
  `1, 2, 3` alphabet of A092782 used here, `TTW(3,3,2)` is the renaming `1 -> 3, 2 -> 3, 3 -> 2`.
* The leading term is `a(0) = Y(1) - Y(0) = 2`; for `n >= 1`, `a(n)` is letter `n` of `TTW(3,3,2)`.
* The same entry notes (N. J. A. Sloane, Jul 22 2019) that these conjectures are now theorems, see the
  paper of Dekking, Shallit and Sloane; this file states the claim, it does not assume it.
* Control: the greedy rule was simulated for 400 terms and agrees with the statement throughout.
-/

namespace OMA.S_oeis_a305374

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

/-- Renaming of the letters: `1 -> 3, 2 -> 3, 3 -> 2`. -/
def code : ℕ → ℕ
  | 3 => 2
  | _ => 3

/-- First differences of `Y` are `2` followed by the tribonacci word on `3, 3, 2`. -/
theorem main : ∀ X Y : ℕ → ℕ, IsGreedy X Y →
    Y 1 = Y 0 + 2 ∧ ∀ n : ℕ, 1 ≤ n → Y (n + 1) = Y n + code (trib (n - 1)) := by
  sorry

end OMA.S_oeis_a305374
