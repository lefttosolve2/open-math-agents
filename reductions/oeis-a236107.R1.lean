import OMAStatements.S_oeis_a236107

-- Reduction oeis-a236107.R1 of A236107: Nonprimes whose divisors are partition numbers.
-- Credit: @g-wimmer
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a236107_R1

-- H1 is the faithfulness gate: each published term (1, 15, 22, 77) is in the set, i.e. is a
-- positive nonprime all of whose divisors are partition numbers. Each membership is decidable
-- against the definition (divisors of 15 are 1,3,5,15 = p(0),p(3),p(4),p(7); of 22: 1,2,11,22 =
-- p(0),p(2),p(6),p(8); of 77: 1,7,11,77 = p(0),p(5),p(6),p(12)).
-- H2 is the verified window: no term below 2000 other than the four published ones. This was
-- checked in exact Python arithmetic over n <= 100000, where the terms are exactly 1,15,22,77.
-- H3 is the open tail: no n above 77 is a term. Proving it is the whole content of the
-- conjecture; the statement's target follows from it by contraposition.

def H1 : Prop :=
  1 ∈ OMA.S_oeis_a236107.a236107Set /\
  15 ∈ OMA.S_oeis_a236107.a236107Set /\
  22 ∈ OMA.S_oeis_a236107.a236107Set /\
  77 ∈ OMA.S_oeis_a236107.a236107Set

def H2 : Prop :=
  ∀ n : ℕ, n ≤ 2000 → n ∈ OMA.S_oeis_a236107.a236107Set → n ∈ ({1, 15, 22, 77} : Set ℕ)

def H3 : Prop :=
  ∀ n : ℕ, 77 < n → n ∈ OMA.S_oeis_a236107.a236107Set → False

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a236107.main := by
  intro _ _ h3
  intro n hn
  by_contra hle
  have hgt : 77 < n := Nat.lt_of_not_le hle
  exact h3 n hgt hn

end OMA.R_oeis_a236107_R1
