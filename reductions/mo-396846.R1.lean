import OMAStatements.S_mo_396846

-- Reduction mo-396846.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_396846_R1

open OMA.S_mo_396846

def H1 : Prop := ∀ (b d l : ℝ), 0 < b → 0 < d → ∀ (j : ℕ) (s t z : ℝ),
    0 ≤ s → 0 ≤ t → 0 < z → z < 1 →
    HasSum (fun i => entry b d l t i j * z^i) (col b d l j t z)

def H2 : Prop := ∀ (b d l : ℝ), col b d l j 0 z = z^j

def H3 : Prop := ∀ (b d l : ℝ), flow b d (t+s) z = flow b d t (flow b d s z)

def H4 : Prop := ∀ (b d l : ℝ), HasDerivAt (fun x => col b d l j x z)
      ((1-z)*(d-b*z)*deriv (fun w => col b d l j t w) z - l*col b d l j t z) t

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_396846.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_396846_R1
