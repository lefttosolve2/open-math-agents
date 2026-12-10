import OMAStatements.S_oeis_a093538

-- Reduction oeis-a093538.R1 of A093538: Number of primes between 10^n and 10^n+100.
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a093538_R1

open OMA.S_oeis_a093538

def H1 : Prop :=
  {n : ℕ | a n = 1}.Infinite

def H2 : Prop :=
  {n : ℕ | 2 ≤ a n}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a093538.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a093538_R1
