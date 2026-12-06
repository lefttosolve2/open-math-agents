import OMAStatements.S_mo_409283

-- Reduction mo-409283.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_409283_R1

open OMA.S_mo_409283

def H1 : Prop := ∀ (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (u v : E), LinearIndependent ℝ ![u,v] →
      (0 < sectional R u v ↔ 0 < inner ℝ (R u v v) u)

def H2 : Prop := ∀ (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (u v : E), (sectional R u v < 0 ↔ inner ℝ (R u v v) u < 0)

def H3 : Prop := ∀ (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (u v : E), sectional (-R) u v = -sectional R u v

def H4 : Prop := ∀ (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (u v : E), ‖(-R) u v v‖ = ‖R u v v‖

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_409283.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_409283_R1
