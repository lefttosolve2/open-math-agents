import OMAStatements.S_oeis_a034293

-- Reduction oeis-a034293.R1 of A034293: Numbers k such that 2^k does not contain the digit 2 (probably finite).
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The single-value claim and the unbounded claim, separated

The pinned statement is a conjunction. Its first conjunct is one finite fact about a single value
(the last listed term of the entry), decided by computation on that number alone; its second
conjunct is the unbounded claim about every remaining value. Neither implies the other: the finite
fact says nothing about indices past it, and the unbounded claim never evaluates the listed value.
Splitting them makes the finite half an immediately closable step and leaves the open half alone.
-/

namespace OMA.R_oeis_a034293_R1

open OMA.S_oeis_a034293

def H1 : Prop :=
  IsTerm 168

def H2 : Prop :=
  ∀ k : ℕ, IsTerm k → k ≤ 168

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a034293.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a034293_R1
