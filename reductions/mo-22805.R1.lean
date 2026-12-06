import OMAStatements.S_mo_22805

-- Reduction mo-22805.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_22805_R1

open OMA.S_mo_22805

def H1 : Prop := S.transpose * form * S = form

def H2 : Prop := S * S = 1

def H3 : Prop := S ≠ 1

def H4 : Prop := ∀ Z : M, siegel Z → (act Z = Z ↔ ∃ a b : ℂ, 0 < a.im ∧ 0 < b.im ∧ Z = diagonal ![a,b])

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_22805.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_22805_R1
