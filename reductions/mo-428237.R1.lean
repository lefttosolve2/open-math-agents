import OMAStatements.S_mo_428237

-- Reduction mo-428237.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_428237_R1

open OMA.S_mo_428237

def H1 : Prop := ∀ σ : ℝ, σ ≠ 0 →
      Function.Injective (alternativeDrift σ)

def H2 : Prop := ∀ σ : ℝ, (∀ d : ℝ, ContDiff ℝ ∞ (alternativeDrift σ d) ∧
        ¬ ∃ c : ℝ, alternativeDrift σ d = fun _ => c)

def H3 : Prop := ∀ σ : ℝ, (∀ d e a b x₀ x₁ : ℝ, ∀ z : ℝ → ℝ,
        IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) z ↔
          IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ e) z)

def H4 : Prop := ∀ σ : ℝ, (∀ d a b x₀ x₁ : ℝ, a < b →
        IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) (line a b x₀ x₁) ∧
        ∀ z : ℝ → ℝ,
          IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) z →
          EqOn z (line a b x₀ x₁) (Icc a b))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_428237.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_428237_R1
