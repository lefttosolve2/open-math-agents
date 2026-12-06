import OMAStatements.S_mo_405249

-- Reduction mo-405249.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_405249_R1

open OMA.S_mo_405249

def H1 : Prop := ∀ (c t x : ℝ), HasDerivAt (fun s : ℝ => (x - c * s)^2) (-2*c*(x-c*t)) t

def H2 : Prop := ∀ (c t x : ℝ), HasDerivAt (fun y : ℝ => (y - c * t)^2) (2*(x-c*t)) x

def H3 : Prop := ∀ (c t x : ℝ), (-2*c*(x-c*t)) + c*(2*(x-c*t)) = 0

def H4 : Prop := ∀ (c t x : ℝ), (x-c*0)^2 = x^2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_405249.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_405249_R1
