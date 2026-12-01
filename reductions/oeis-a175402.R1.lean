import OMAStatements.S_oeis_a175402

-- Reduction oeis-a175402.R1 of A175402: a(n) is the number of iterations of {r -> (((D1^D2)^D3)^...)^Dk, where D_k is the k-th decimal digit of r} needed to reach a one-d
-- Credit: @g-wimmer
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a175402_R1

-- H1 is the exact orbit of the witness 29: 29 -> 512 -> 25 -> 32 -> 9, five decidable equations
-- computed from the definition of step. It is strictly stronger than the existential conjunct of
-- main, which only asks for some n whose first four iterates are at least two digits.
-- H2 is the universal half of the conjecture, the open part: every n reaches a one-digit number
-- within 4 iterations.

def H1 : Prop :=
  OMA.S_oeis_a175402.step^[0] 29 = 29 /\
  OMA.S_oeis_a175402.step^[1] 29 = 512 /\
  OMA.S_oeis_a175402.step^[2] 29 = 25 /\
  OMA.S_oeis_a175402.step^[3] 29 = 32 /\
  OMA.S_oeis_a175402.step^[4] 29 = 9

def H2 : Prop :=
  ∀ n : ℕ, ∃ k ≤ 4, OMA.S_oeis_a175402.step^[k] n < 10

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a175402.main := by
  intro _ h2
  refine ⟨h2, ⟨29, ?_⟩⟩
  intro k hk
  interval_cases k
  · show 10 ≤ 29; decide
  · show 10 ≤ 512; decide
  · show 10 ≤ 25; decide
  · show 10 ≤ 32; decide

end OMA.R_oeis_a175402_R1
