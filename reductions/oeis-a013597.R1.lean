import OMAStatements.S_oeis_a013597

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a013597.R1: the gap from 2^n to the next prime: no Sierpinski value, and the quadratic bound

A013597 is `a(n) = nextprime(2^n) - 2^n`.  The entry records two conjectures of Thomas Ordowski,
whose conjunction is `main`:

* `H1`: no term of the sequence is a Sierpinski number, i.e. for every `n` there is an `m ≥ 1` with
  `a(n) * 2^m + 1` prime.
* `H2`: `2 a(n) < n^2` for every `n > 1`.

`H1` is an escape statement about each single value of `a`, `H2` a growth statement about the
values themselves; neither follows from the other.
-/

namespace OMA.R_oeis_a013597_R1

open OMA.S_oeis_a013597

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, ¬ IsSierpinski (a n))

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → 2 * a n < n ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a013597.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a013597_R1
