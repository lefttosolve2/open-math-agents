import OMAStatements.S_oeis_a240824

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a240824.R1: the two meta-Fibonacci immortality conjectures split apart

A240824 records, for each `n`, the first index at which the meta-Fibonacci sequence
`f(k) = k` for `k ≤ n`, `f(k) = f(k - f(k-3)) + f(k - f(k-n))` stops being defined, or 0 if it is
defined forever. The entry notes that `a(6) = 0` and `a(12) = 0` are only conjectures: for these
two parameters the sequence is believed to be immortal. The target is their conjunction.

* `H1`: `n = 6` is immortal.
* `H2`: `n = 12` is immortal.

The two parameters behave completely differently (both survived index 200000 in the data while
their neighbours died early), and no argument for one transfers to the other, so they are
separate steps.
-/

namespace OMA.R_oeis_a240824_R1

open OMA.S_oeis_a240824

/-- The meta-Fibonacci sequence with parameter 6 is defined at every index. -/
def H1 : Prop :=
  Immortal 6

/-- The meta-Fibonacci sequence with parameter 12 is defined at every index. -/
def H2 : Prop :=
  Immortal 12

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240824.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a240824_R1
