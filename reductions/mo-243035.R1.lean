import OMAStatements.S_mo_243035

-- Reduction mo-243035.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_243035_R1

open OMA.S_mo_243035

def H1 : Prop := ∀ (n p q : ℕ) (r : ℝ), 0 < r →
  (∀ u : Forms n, Pure p q u → Pure p q (symbol r u))

def H2 : Prop := ∀ (n p q : ℕ) (r : ℝ), (∀ v : Forms n, Pure p q v → ∃! u : Forms n, Pure p q u ∧ symbol r u = v)

theorem main : H1 → H2 → type_of% @OMA.S_mo_243035.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_243035_R1
