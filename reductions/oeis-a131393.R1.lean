import OMAStatements.S_oeis_a131393

-- Reduction oeis-a131393.R1 of A131393: Conjectured permutation of the positive integers using Rule 2 with a(1)=1.
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a131393_R1

open OMA.S_oeis_a131393

def H1 : Prop :=
  Function.Injective a

def H2 : Prop :=
  Set.range a = {m : Nat | 0 < m}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131393.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a131393_R1
