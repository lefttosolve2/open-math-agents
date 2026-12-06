import OMAStatements.S_mo_513670

-- Reduction mo-513670.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_513670_R1

open OMA.S_mo_513670

def H1 : Prop := (∀ (q : ℝ), 0 ≤ q → q ≤ 1 → ∀ w r s : ℕ,
      huntingGF q w r s =
        ∑ j ∈ Finset.range (min w (min r s) + 1), tailT q w r s j)

def H2 : Prop := Summable (realProductTerm (1 / 16) 1 (1 / 2) (1 / 2))

def H3 : Prop := Summable (realProductTerm (1 / 16) (1 / 2) (1 / 2) 1)

def H4 : Prop := realGenerating (1 / 16) 1 (1 / 2) (1 / 2) <
      realGenerating (1 / 16) (1 / 2) (1 / 2) 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_513670.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_513670_R1
