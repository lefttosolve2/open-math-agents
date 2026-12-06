import OMAStatements.S_mo_350368

-- Reduction mo-350368.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_350368_R1

open OMA.S_mo_350368

def H1 : Prop := (∀ α : ℝ, 0 ≤ α → α < Real.pi / 2 → ∀ x t : ℝ, 0 < x →
      |(parameter x t).arg| ≤ α → |t| ≤ 1 / (2 * Real.pi * Real.cos α))

def H2 : Prop := ∀ α : ℝ, 0 ≤ α → α < Real.pi / 2 → ∀ᶠ x : ℝ in atTop,
      |x| ≤ 10 * x

def H3 : Prop := α < |(parameter x x).arg|

def H4 : Prop := 2 * Real.pi ≤ ‖parameter x x‖

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_350368.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_350368_R1
