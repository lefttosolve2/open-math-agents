import OMAStatements.S_mo_496331

-- Reduction mo-496331.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_496331_R1

open OMA.S_mo_496331

def H1 : Prop := (∀ p x y : Plane, dot ((2 • p - x) - (2 • p - y))
      ((2 • p - x) - (2 • p - y)) = dot (x-y) (x-y))

def H2 : Prop := ContDiff ℝ ⊤ (fun x : Plane => alpha x (u x))

def H3 : Prop := (∀ x : Plane, HasFDerivAt (fun y => alpha y (u y)) J x)

def H4 : Prop := (∀ v w : Plane, dot (J v) w + dot v (J w) = 0) ∧ (∀ x : Plane, fderiv ℝ (fun y => alpha y (u y)) x (1,0) ≠
      alpha x (fderiv ℝ u x (1,0)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_496331.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_496331_R1
