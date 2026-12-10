import OMAStatements.S_oeis_a359480

-- Reduction oeis-a359480.R1 of A359480: Number of Q-isomorphism classes of elliptic curves E/Q with good reduction away from 2 and prime(n).
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a359480_R1

open OMA.S_oeis_a359480

def H1 : Prop :=
  a 2 = 752

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → a n ≤ a 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359480.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a359480_R1
