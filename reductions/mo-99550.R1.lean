import OMAStatements.S_mo_99550

-- Reduction mo-99550.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_99550_R1

open OMA.S_mo_99550

def H1 : Prop := (∀ p q : ℕ, 1 ≤ p → p ≤ 1 → 1 ≤ q → q ≤ 1 → ¬ p ≠ q)

def H2 : Prop := rows.card = 14

def H3 : Prop := (2 • omegaOne : ℚ × ℚ) = (2, 0)

def H4 : Prop := dimB2 ((2 • omegaOne : ℚ × ℚ).1) ((2 • omegaOne : ℚ × ℚ).2) = 14 ∧ dimB2 1 1 = 10

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_99550.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_99550_R1
