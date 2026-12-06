import OMAStatements.S_mo_405919

namespace OMA.R_mo_405919_R1

open OMA.S_mo_405919
open scoped ContDiff

/-- Positive smooth Goursat data admit distinct germs. -/
def H1 : Prop :=
  ∀ (K : Point → ℝ) (a b : ℝ → ℝ) (r : ℝ), 0 < r →
    ContDiffOn ℝ ∞ K (square r) → (∀ z ∈ square r, 0 < K z) →
    ContDiffOn ℝ ∞ a (axisInterval r) → ContDiffOn ℝ ∞ b (axisInterval r) →
    (∀ t ∈ axisInterval r, 0 < a t ∧ 0 < b t) →
    ∃ (h : ℝ) (α₁ β₁ α₂ β₂ : Point → ℝ), 0 < h ∧ h ≤ r ∧
      HasSmoothGoursatSolution K a b h α₁ β₁ ∧
      HasSmoothGoursatSolution K a b h α₂ β₂ ∧
      ¬ ∃ t : ℝ, 0 < t ∧ t ≤ h ∧
        Set.EqOn α₁ α₂ (square t) ∧ Set.EqOn β₁ β₂ (square t)

/-- A positive constant coefficient admits an analytic nonpolynomial pair. -/
def H2 : Prop :=
  ∀ k : ℝ, 0 < k →
    ∃ (h : ℝ) (α β : Point → ℝ), 0 < h ∧
      SolvesOn (fun _ => k) α β (square h) ∧
      AnalyticOnNhd ℝ α (square h) ∧ AnalyticOnNhd ℝ β (square h) ∧
      NonPolynomialOn α (square h) ∧ NonPolynomialOn β (square h)

theorem main : H1 → H2 → type_of% @OMA.S_mo_405919.main :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_mo_405919_R1
