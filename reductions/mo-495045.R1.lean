import OMAStatements.S_mo_495045

-- Reduction mo-495045.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_495045_R1

open OMA.S_mo_495045

def H1 : Prop := (∀ r : ℝ, r < Real.sqrt 3 →
      -dilogRePi6 r
        + (1 / 12) * dilogReal (-((r / (Real.sqrt 3 - r)) ^ 3))
        - (3 / 4) * dilogReal (-r / (Real.sqrt 3 - r))
        + (1 / 4) * dilogReal (r * (Real.sqrt 3 - r)) = 0)

def H2 : Prop := (∀ r : ℝ, (Real.sqrt 3 - Real.sqrt 7) / 2 < r → r < Real.sqrt 3 / 2 →
      (-dilogC (((Real.sqrt 3 : ℂ) / 2 + Complex.I / 2) * (r : ℂ))
        + (1 / 12 : ℂ) * dilogC ((-((r / (Real.sqrt 3 - r)) ^ 3) : ℝ))
        - (3 / 4 : ℂ) * dilogC ((-r / (Real.sqrt 3 - r) : ℝ))
        + (1 / 4 : ℂ) * dilogC ((r * (Real.sqrt 3 - r) : ℝ))).re = 0)

def H3 : Prop := (∀ r : ℝ, r < 1 →
      -dilogReal r + (1 / 3) * dilogReal (r ^ 3) - 2 * dilogRe2Pi3 r = 0)

def H4 : Prop := (∀ r : ℝ, |r| < 1 →
      (-dilogC (r : ℂ)
        + (1 / 3 : ℂ) * dilogC ((r ^ 3 : ℝ))
        - 2 * dilogC ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3))).re = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_495045.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_495045_R1
