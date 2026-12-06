import OMAStatements.S_oeis_a391602
import Mathlib

-- Reduction oeis-a391602.R1 of A391602: a(n) is the largest number m such that A391449(m) = n.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`IsGreatest` is membership plus an upper bound. Membership of `80061344` is the single arithmetic
check `delta 80061344 = 1`. The upper bound, that no larger `m` has `delta m = 1`, is the open half.
-/

namespace OMA.R_oeis_a391602_R1

open OMA.S_oeis_a391602

/-- The recorded value has delta equal to 1. -/
def H1 : Prop := delta 80061344 = 1

/-- No larger natural number has delta equal to 1. -/
def H2 : Prop := ∀ m : ℕ, 80061344 < m → delta m ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391602.main := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · exact ⟨by omega, h1⟩
  · intro m hm
    by_contra hle
    exact h2 m (by omega) hm.2

end OMA.R_oeis_a391602_R1
