import OMAStatements.S_oeis_a006950

-- Reduction oeis-a006950.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a006950_R1

open OMA.S_oeis_a006950

def H1 : Prop := a 0 = 1

def H2 : Prop := ∀ n : ℕ,
    a (n+1) = (∑ j ∈ range (n+1), entry (n+1) (j+1))

def H3 : Prop := a n = entry (n+1) 1

def H4 : Prop := a n = col2 n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a006950.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a006950_R1
