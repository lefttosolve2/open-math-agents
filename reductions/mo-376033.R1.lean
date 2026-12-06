import OMAStatements.S_mo_376033

-- Reduction mo-376033.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_376033_R1

open OMA.S_mo_376033

def H1 : Prop := ∀ f : ℝ → ℝ, ConvexOn ℝ (Ioi 0) f → f 1 = 0 →
  ConvexOn ℝ (Ioi 0) (perspectiveDual f)

def H2 : Prop := ∀ f : ℝ → ℝ, perspectiveDual f 1 = 0

def H3 : Prop := ∀ f : ℝ → ℝ, EqOn (perspectiveDual (perspectiveDual f)) f (Ioi 0)

def H4 : Prop := ∀ f : ℝ → ℝ, ∀ u v : ℝ, conjugateEpigraph (perspectiveDual f) u v ↔ conjugateEpigraph f (-v) (-u)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_376033.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_376033_R1
