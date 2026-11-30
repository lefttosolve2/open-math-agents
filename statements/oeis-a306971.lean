import Mathlib

/-!
# OEIS A306971: initial values whose trajectory under x -> A306938(x) reaches 1

Source: https://oeis.org/A306971
Credit: @synrize

A306971 (Amiram Eldar, 2019) is defined as: the number of initial values `x <= 10^n` whose
trajectory under the iteration `x -> A306938(x)` reaches `1`, where A306938 is the map

  `n -> n / 3` if `n` is divisible by `3`, and `n -> floor(n * sqrt 3)` otherwise.

Its data line starts `7, 23, 63, 175, 459, 1349, 3506, 8820, 21897` (offset 1), and the comment
records te Riele's conjecture (H. J. J. te Riele, Iteration of number-theoretic functions,
Nieuw Archief voor Wiskunde (4) 1 (1983), 345-360, Example III.3):

  te Riele noted that of the first initial values <= 10^5 only 459 have a trajectory that
  reaches 1 and conjectured that almost all trajectories tend to infinity.

Claim formalised here: almost all trajectories tend to infinity, i.e. the set of initial values
whose trajectory reaches `1` has asymptotic density `0`.  In the notation of the sequence: the
number `a(n)` of initial values `x <= 10^n` whose trajectory reaches `1` satisfies
`a(n) / 10^n -> 0` as `n` tends to infinity.

Conventions: the trajectory of `x` is `x, f x, f (f x), ...`, and it reaches `1` when some
iterate of `f` on `x` is `1` (the zeroth iterate included, so `x = 1` counts); `f` is A306938 and
`floor(n * sqrt 3)` is `Nat.floor ((n : ℝ) * Real.sqrt 3)`.  The initial values counted are
`1 <= x <= 10^n`, matching the data of the entry (offset 1).

Data check: a direct computation with this definition gives `a(1) = 7` (the initial values
`1, 2, 3, 4, 6, 7, 9` of `1, ..., 10` reach `1`, as the example of the entry states),
`a(2) = 23`, `a(3) = 63`, `a(4) = 175` and `a(5) = 459`, matching the data line and the value
`459` quoted in the comment.
-/

namespace OMA.S_oeis_a306971

/-- A306938: `n / 3` if `3` divides `n`, and `floor(n * sqrt 3)` otherwise. -/
noncomputable def f (n : ℕ) : ℕ :=
  if 3 ∣ n then n / 3 else Nat.floor ((n : ℝ) * Real.sqrt 3)

/-- The trajectory of `n` reaches `1`. -/
def ReachesOne (n : ℕ) : Prop := ∃ k : ℕ, f^[k] n = 1

/-- A306971(n): the number of initial values `x <= 10^n` whose trajectory reaches `1`. -/
noncomputable def a (n : ℕ) : ℕ := {x : ℕ | 0 < x ∧ x ≤ 10 ^ n ∧ ReachesOne x}.ncard

/-- te Riele's conjecture: almost all trajectories tend to infinity, i.e. the number of initial
values `x <= 10^n` whose trajectory reaches `1` is `o(10^n)`. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((10 : ℝ) ^ n)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a306971
