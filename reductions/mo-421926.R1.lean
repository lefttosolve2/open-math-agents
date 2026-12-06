import OMAStatements.S_mo_421926

-- Reduction mo-421926.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_421926_R1

open OMA.S_mo_421926

def H1 : Prop := reps.card = 8

def H2 : Prop := ∀ x y : ℤ, x^2+y^2=5 →
    -2 ≤ x

def H3 : Prop := x ≤ 2

def H4 : Prop := -2 ≤ y ∧ y ≤ 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_421926.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_421926_R1
