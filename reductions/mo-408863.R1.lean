import OMAStatements.S_mo_408863

-- Reduction mo-408863.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_408863_R1

open OMA.S_mo_408863

def H1 : Prop := ∀ t u w : ℤ, ((u ^ 2 - t * w) % 2 = 1 → D t u w % 4 = 1)

def H2 : Prop := ∀ t u w : ℤ, ((u ^ 2 - t * w) % 2 = 0 → D t u w % 16 = 0 ∨ D t u w % 16 = 4)

def H3 : Prop := ∀ t u w : ℤ, D t u w % 16 ≠ 8

def H4 : Prop := ∀ t u w : ℤ, D t u w % 16 ≠ 12

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_408863.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_408863_R1
