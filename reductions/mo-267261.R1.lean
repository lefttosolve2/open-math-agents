import OMAStatements.S_mo_267261

-- Reduction mo-267261.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_267261_R1

open OMA.S_mo_267261

def H1 : Prop := ∀ t : ℝ, 0 < t →
    HasSum (fun n : ℕ => Real.exp (-((n : ℝ) * t))) (1 / (1 - Real.exp (-t)))

def H2 : Prop := ∀ t : ℝ, 1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2)))

def H3 : Prop := ∀ t : ℝ, 1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (2 * Real.sinh (t / 2))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_267261.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_mo_267261_R1
