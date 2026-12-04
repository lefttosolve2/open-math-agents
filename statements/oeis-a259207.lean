import Mathlib

/-!
# OEIS A259207: 5x + 1 sequence beginning at 5

Source: https://oeis.org/A259207

The `5x + 1` map sends an odd `x` to `5x + 1` and an even `x` to `x / 2`.
A259207 lists the trajectory of `5` under this map:

`5, 26, 13, 66, 33, 166, 83, 416, 208, 104, 52, 26, 13, 66, 33, ...`

As the entry notes, this demonstrates that - in contrast with the open `3x + 1`
conjecture - not every `5x + 1` trajectory reaches `1`: from `a 1 = 26` onwards
the trajectory repeats the cycle
`26, 13, 66, 33, 166, 83, 416, 208, 104, 52`
of period `10` forever.
-/

namespace OMA.S_oeis_a259207

/-- The `5x + 1` map: an even argument is halved, an odd one is sent to `5x + 1`. -/
def step (x : ℕ) : ℕ :=
  if 2 ∣ x then x / 2 else 5 * x + 1

/-- A259207(n): the value reached from `5` by `n` iterations of the `5x + 1` map. -/
def a : ℕ → ℕ
  | 0 => 5
  | n + 1 => step (a n)

/-- The trajectory of `5` under the `5x + 1` map enters at `a 1 = 26` a cycle of
period `10`, through `26, 13, 66, 33, 166, 83, 416, 208, 104, 52`, and repeats it
forever; in particular it never reaches `1`. -/
theorem main : a 1 = 26 ∧ ∀ k : ℕ, a (k + 11) = a (k + 1) := by
  sorry

end OMA.S_oeis_a259207
