import OMAStatements.S_oeis_a219558

-- Reduction oeis-a219558.R1 of A219558: Number of odd prime pairs {p,q} (p>q) such that p+(1+(n mod 2))q=n and ((p-1-(n mod 2))/q)=((q+1)/p)=1 where (-) denotes the Legen
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a219558_R1

open OMA.S_oeis_a219558

def H1 : Prop :=
  (∀ m : ℤ, 0 < s m)

def H2 : Prop :=
  ∀ e ∈ vals, s e.1 = e.2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219558.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a219558_R1
