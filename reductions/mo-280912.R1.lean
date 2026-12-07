import OMAStatements.S_mo_280912

-- Reduction mo-280912.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_280912_R1

open OMA.S_mo_280912

def H1 : Prop := (∀ x y, 0 ≤ p x y ∧ 0 ≤ q x y)

def H2 : Prop := (∑ x, ∑ y, p x y) = 1

def H3 : Prop := (∑ x, ∑ y, q x y) = 1

def H4 : Prop := (∑ y, Real.sqrt (∑ x, pm x * (p x y / pm x - q x y / qm x) ^ 2)) = 0 ∧ (∑ x, ∑ y, |p x y - q x y|) = 1 / 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_280912.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_280912_R1
