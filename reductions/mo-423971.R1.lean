import OMAStatements.S_mo_423971

-- Reduction mo-423971.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_423971_R1

open OMA.S_mo_423971

def H1 : Prop := (∀ x : V, ∀ b : ℤ, (b = 0 ∨ b = 1) → ∃ p : Z, colour p = b ∧ cell p x)

def H2 : Prop := (∀ p q : Z, (∃ x : V, core p x ∧ core q x) → p = q ∨ step p q)

def H3 : Prop := (∀ p q : Z, step p q → colour p ≠ colour q ∧ ∃ x : V, core p x ∧ core q x)

def H4 : Prop := (∀ p : Z, colour (turnZ p) = 1 - colour p ∧ ∀ x : V, cell (turnZ p) (turnV x) ↔ cell p x) ∧ (∀ x : V, cell origin x ∧ cell east x ↔ bipyramid x) ∧ (∀ p q : Z, step p q → ∃ (σ : I ≃ I) (s : ℝ), (s = 1 ∨ s = -1) ∧
      ∀ x : V, (cell p x ∧ cell q x) ↔ bipyramid (frame p x σ s)) ∧ (3/4 : ℝ) ≠ 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_423971.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_423971_R1
