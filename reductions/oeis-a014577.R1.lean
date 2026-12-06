import OMAStatements.S_oeis_a014577

-- Reduction oeis-a014577.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a014577_R1

open OMA.S_oeis_a014577

def H1 : Prop := row 0 = [-1]

def H2 : Prop := row 1 = [-1, I]

def H3 : Prop := row 2 = [-1, I, 1, I]

def H4 : Prop := row 3 = [-1, I, 1, I, 1, -I, 1, I] ∧ row 4 = [-1, I, 1, I, 1, -I, 1, I, 1, -I, -1, -I, 1, -I, 1, I] ∧ ∀ n, 1 ≤ n →
      row (n + 1) = row n ++ ((row n).take (2 ^ (n - 1))).map (fun z => -z) ++
        (row n).drop (2 ^ (n - 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a014577.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a014577_R1
