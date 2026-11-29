import Mathlib

/-!
# A094405: a(1) = 1; a(n) = (sum of previous terms) mod n

Source: https://oeis.org/A094405
Credit: @gaudinfrederic

Conjecture (Zak Seidov, in the entry): "For any seed a(1) the sequence
'a(n) = (sum of previous terms) mod n' ends with repeating constant."

## Encoding

* `step` appends to a list of the first `m` terms the next term
  `a (m + 1) = (sum of the list) % (m + 1)`.
* `a s n` is the `n`-th term of the sequence started with seed `a 1 = s`
  (`n ≥ 1`): the last entry of `step^[n - 1] [s]`, read with `List.getD`
  (the index `n - 1` is always in range).
* The conjecture is the eventual constancy of the sequence for every
  positive seed: `∀ s ≥ 1, ∃ c N, ∀ n ≥ N, a s n = c`. The OEIS data for the
  seed `s = 1` starts `1, 1, 2, 0, 4, 2, 3, 5, 0, 8, 4, 6, ...`.
-/

namespace OMA.S_oeis_a094405

/-- Append the next term `(sum of the list) % (length + 1)`. -/
def step (L : List ℕ) : List ℕ := L ++ [L.sum % (L.length + 1)]

/-- `a s n`: the `n`-th term of the mod-sum sequence with seed `s`, `n ≥ 1`. -/
def a (s n : ℕ) : ℕ := (step^[n - 1] [s]).getD (n - 1) 0

/-- The conjecture on A094405. -/
theorem main : ∀ s : ℕ, 1 ≤ s → ∃ c N : ℕ, ∀ n : ℕ, N ≤ n → a s n = c := by
  sorry

end OMA.S_oeis_a094405
