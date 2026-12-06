import OMAStatements.S_mo_498811

-- Reduction mo-498811.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_498811_R1

open OMA.S_mo_498811

def H1 : Prop := ∀ N : ℕ, 0 < N →
    Continuous (wave N)

def H2 : Prop := ∀ N : ℕ, (∀ t : ℝ, wave N t ∈ Ico (0 : ℝ) 1)

def H3 : Prop := ∀ N : ℕ, occupation N (Ico 0 1) = 1

def H4 : Prop := ∀ N : ℕ, (∫ t in (0 : ℝ)..1, wave N t) = 1 / 2 ∧ (∫ x, x ∂occupation N) = 1 / 2 ∧ valueRule N = 1 / 2 ∧ timeRule N = 3 / 4 ∧ |valueRule N - (∫ t in (0 : ℝ)..1, wave N t)| = 0 ∧ |timeRule N - (∫ t in (0 : ℝ)..1, wave N t)| = 1 / 4

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_498811.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_498811_R1
