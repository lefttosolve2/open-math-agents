import OMAStatements.S_oeis_a030112

-- Reduction oeis-a030112.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a030112_R1

open OMA.S_oeis_a030112

def H1 : Prop := ∀ k : ℕ, 2 ≤ k →
    Tendsto (fun n : ℕ => (glass k n : ℝ)/(rate k)^n) atTop (𝓝 (leading k))

def H2 : Prop := ∀ k : ℕ, rate k = (1/2)/Real.cos (k*Real.pi/(2*(k:ℝ)+1))

def H3 : Prop := ∀ k : ℕ, 1 < leading k

def H4 : Prop := ∀ k : ℕ, leading k < 2 ∧ IsAlgebraic ℚ (leading k) ∧ (minpoly ℚ (leading k)).natDegree = (2*k+1).totient/2 ∧ ∀ z : ℝ, 1 < z → Polynomial.aeval z (minpoly ℚ (leading k)) = 0 → z=leading k

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a030112.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a030112_R1
