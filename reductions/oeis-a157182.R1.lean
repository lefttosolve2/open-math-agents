import OMAStatements.S_oeis_a157182

-- Reduction oeis-a157182.R1 of A157182: Square array such that horizontal and vertical neighbors add to a prime, read by antidiagonals, filled the greedy way using positi
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a157182_R1

open OMA.S_oeis_a157182

def H1 : Prop :=
  Function.Injective a

def H2 : Prop :=
  Set.range a = {m : ℕ | 0 < m}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a157182.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a157182_R1
