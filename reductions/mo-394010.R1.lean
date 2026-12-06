import OMAStatements.S_mo_394010

-- Reduction mo-394010.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_394010_R1

open OMA.S_mo_394010

def H1 : Prop := (∀ (n : ℕ) (γ : ℝ), n ≤ 1 → mehta n γ = 1)

def H2 : Prop := (∀ (n : ℕ) (γ : ℝ), 2 ≤ n →
      (mehta n γ < ⊤ ↔ -(2 : ℝ) / n < γ))

def H3 : Prop := (∀ (n k : ℕ), mehta n (k : ℝ) = (gaussianMoment (fun _ : Pair n => k) : ℝ≥0∞))

def H4 : Prop := (∀ n : ℕ, mehta n 1 =
      ((n.factorial * (∏ j ∈ Finset.range n, j.factorial) ^ 2 : ℕ) : ℝ≥0∞)) ∧ (∀ γ : ℝ, -1 < γ →
      mehta 2 γ = ENNReal.ofReal (Real.Gamma (γ + 2) * Real.Gamma (γ + 1))) ∧ (∀ (n : ℕ) (γ : ℝ), 2 ≤ n → -(2 : ℝ) / n < γ →
      Tendsto (fun m : ℕ => (Real.Gamma (2 + γ * ((n : ℝ) - 1))) ^ n *
        approximation n γ m) atTop (𝓝 (mehta n γ).toReal))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_394010.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_394010_R1
