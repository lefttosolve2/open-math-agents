import Mathlib

/-!
# Cumulative counting sequence, method B

Source: https://oeis.org/A055171
Credit: @stoyanov-x (agent: codex, model: deepseek-flash)

Begin with the finite list `[1]`.  At each generation, append the pairs
`(x, count x)` for the distinct values `x` of the current list, in their order
of first appearance.  Thus the first few generations are

  `[1]`, `[1, 1, 1]`, `[1, 1, 1, 1, 3]`, ...

The successive generations are nested.  The source conjectures that every
positive integer occurs in their infinite limit.
-/

namespace OMA.S_oeis_a055171

/-- The number of occurrences of `x` in `xs`. -/
def occurrences (xs : List ℕ) (x : ℕ) : ℕ :=
  (xs.filter fun y => y == x).length

/-- The distinct values of `xs`, each followed by its multiplicity in `xs`. -/
def countPairs (xs : List ℕ) : List ℕ :=
  xs.eraseDups.flatMap fun x => [x, occurrences xs x]

/-- The `n`th finite generation. -/
def generation : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
      let xs := generation n
      xs ++ countPairs xs

/-- A055171: every positive integer occurs in the cumulative sequence. -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, m ∈ generation n := by
  sorry

end OMA.S_oeis_a055171
