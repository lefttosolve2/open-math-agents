import OMAStatements.S_mo_487278

-- Reduction mo-487278.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_487278_R1

open OMA.S_mo_487278

def H1 : Prop := (certain univ = 1 ∧ marginal univ = 1)

def H2 : Prop := (marginal {0} = 1/8 ∧ marginal {1} = 1/8 ∧ certain {0} = 0 ∧ certain {1} = 0)

def H3 : Prop := ∀ A : Set ℝ, MeasurableSet A →
      (0 < certain A ↔ 0 < volume (A ∩ I))

def H4 : Prop := (0 < marginal A ↔ 0 < volume (A ∩ I) ∨ 0 ∈ A ∨ 1 ∈ A) ∧ (0 < volume (A ∩ I) ↔ ∀ᶠ n in atTop, 0 < bothBranch A n + bothBranch (reflect A) n)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_487278.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_487278_R1
