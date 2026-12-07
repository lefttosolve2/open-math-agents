import OMAStatements.S_mo_231675

-- Reduction mo-231675.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_231675_R1

open OMA.S_mo_231675

def H1 : Prop := ∀ d t : ℕ, 0 < d →
    (∀ x : ℕ, ((x : ℝ) / d ≤ t ↔ x ≤ d * t))

def H2 : Prop := ∀ d t : ℕ, (Finset.Icc 0 (d * t)).card = d * t + 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_231675.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_231675_R1
