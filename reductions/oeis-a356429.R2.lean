import OMAStatements.S_oeis_a356429

-- Reduction oeis-a356429.R2 of A356429: Smallest m such that A356428(m) = n, or -1 if there is no such m.
-- Credit: @xup5
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a356429: every value of A356428 is attained iff A356428 is unbounded

The OEIS entry says the conjecture would follow if A356428 is unbounded. This reduction makes
that remark exact.

* `H1` (elementary, no open input): the values of A356428 have no gaps. Along the iteration
  `x -> x - gpf x` the greatest prime factor never decreases (if `x = p * k` with `p = gpf x`,
  then `x - p = p * (k - 1)`), so the number of distinct greatest prime factors seen from `x`
  drops by at most one per step and reaches `0`. Hence every value below `A356428 m` is
  `A356428` of some point on the chain of `m`.
* `H2` (the open core): A356428 is unbounded.
-/

namespace OMA.R_oeis_a356429_R2

open OMA.S_oeis_a356429

/-- No gaps: every value at most `A356428 m` is a value of `A356428`. -/
def H1 : Prop := ∀ m n : ℕ, n ≤ A356428 m → ∃ m' : ℕ, A356428 m' = n

/-- The open core: `A356428` is unbounded. -/
def H2 : Prop := ∀ N : ℕ, ∃ m : ℕ, N ≤ A356428 m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356429.main := by
  intro h1 h2 n
  obtain ⟨m, hm⟩ := h2 n
  exact h1 m n hm

end OMA.R_oeis_a356429_R2
