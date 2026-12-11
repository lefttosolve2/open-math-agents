import OMAStatements.S_oeis_a030547

-- Reduction oeis-a030547.R1 of A030547.
-- Credit: @HamsaOmar-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite part: every positive starting value below 196 reaches a palindrome
-- (checked computationally: all n < 196 reach one within 24 reverse-and-add steps).
-- H2 is the open core: starting from 196, no iterate is a palindrome (the Lychrel candidate).

namespace OMA.R_oeis_a030547_R1

open OMA.S_oeis_a030547

/-- Finite part: the statement for every positive starting value below 196. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n < 196 → reachesPalindrome n

/-- Open core: the reverse-and-add iteration starting from 196 never reaches a palindrome. -/
def H2 : Prop := neverReachesPalindrome 196

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a030547.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a030547_R1
