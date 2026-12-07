import OMAStatements.S_mo_426020

-- Reduction mo-426020.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_426020_R1

open OMA.S_mo_426020

def H1 : Prop := (∀ (N : ℕ) (z : ℂ), ∃ T ≤ N, escapeScore N z = (T : ℝ) ∧
      (∀ j < T, ‖orbit z j‖ ≤ 2) ∧ (T < N → 2 < ‖orbit z T‖))

def H2 : Prop := (∀ (N : ℕ) (z : ℂ), (∀ n < N, Complex.normSq (orbit z n) ≠ 4) →
      ∀ᶠ w in 𝓝 z, escapeScore N w = escapeScore N z)

def H3 : Prop := (∀ (N m k : ℕ) (a b c d : ℝ), 0 < m → 0 < k → a < b → c < d →
      |pixelMean N a b c d - midpointMean N m k a b c d| ≤
        2*((2:ℝ)^N-1)*(1/(m:ℝ)+1/(k:ℝ)))

def H4 : Prop := (|pixelMean 2 (7/4) (23/8) (-1/100) (1/100) - midpointMean 2 2 2 (7/4) (23/8) (-1/100) (1/100)| <
      |pixelMean 2 (7/4) (23/8) (-1/100) (1/100) - gaussTwoMean 2 (7/4) (23/8) (-1/100) (1/100)|)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_426020.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_426020_R1
