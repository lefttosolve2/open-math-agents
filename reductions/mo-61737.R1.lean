import OMAStatements.S_mo_61737

-- Reduction mo-61737.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_61737_R1

open OMA.S_mo_61737

def H1 : Prop := ∀ Y : ℝ, 0 < Y →
      (∀ z : H, rho Y z = Y * u z)

def H2 : Prop := ∀ Y : ℝ, (∀ t : ℝ, 0 < t → rhoExt Y t = rho Y (boundaryCurve t))

def H3 : Prop := ∀ Y : ℝ, (∀ t : ℝ, 0 < t → rhoExt Y t = Y * t)

def H4 : Prop := ∀ Y : ℝ, HasDerivAt (rhoExt Y) Y 0 ∧ Y ≠ 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_61737.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_61737_R1
