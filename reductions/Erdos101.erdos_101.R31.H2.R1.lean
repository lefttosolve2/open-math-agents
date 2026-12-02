import OMAReductions.R_Erdos101_erdos_101_R31
import Mathlib

-- Reduction Erdos101.erdos_101.R31.H2.R1 of step Erdos101.erdos_101.R31.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos101_erdos_101_R31.H2` by the slope multiplicity of the four-point
slope-intercept family `M : Finset (ℝ × ℝ)`:
- `H1`: parallel-rich slope regime where `2 * (M.image Prod.fst).card ≤ M.card`
  (average parallel slope-fiber size is at least `2`).
- `H2`: near-injective slope regime where `M.card < 2 * (M.image Prod.fst).card`
  (more than half of `M` realizes distinct slopes).
-/

namespace OMA.R_Erdos101_erdos_101_R31_H2_R1

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Parallel-rich slope regime: at most half as many distinct slopes as four-point lines in `M`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (X : Finset ℝ) (f : ℝ → ℝ) (M : Finset (ℝ × ℝ)),
      N ≤ X.card →
      12 * M.card ≤ X.card * (X.card - 1) →
      ε * (X.card : ℝ) ^ 2 < (M.card : ℝ) →
      (∀ m c : ℝ, (X.filter (fun x => f x = m * x + c)).card ≤ 4) →
      (∀ mc ∈ M, (X.filter (fun x => f x = mc.1 * x + mc.2)).card = 4) →
      (∀ m : ℝ, 4 * (M.filter (fun mc => mc.1 = m)).card ≤ X.card) →
      (∀ x ∈ X, 3 * (M.filter (fun mc => f x = mc.1 * x + mc.2)).card ≤ X.card - 1) →
      (∀ mc ∈ M, ∃ x₀ x₁ x₂ x₃ : ℝ,
        x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
        X.filter (fun x => f x = mc.1 * x + mc.2) = {x₀, x₁, x₂, x₃} ∧
        (f x₁ - f x₀) / (x₁ - x₀) = mc.1 ∧
        (f x₂ - f x₁) / (x₂ - x₁) = mc.1 ∧
        (f x₃ - f x₂) / (x₃ - x₂) = mc.1 ∧
        (f x₂ - f x₁) * (x₁ - x₀) = (f x₁ - f x₀) * (x₂ - x₁) ∧
        (f x₃ - f x₂) * (x₂ - x₁) = (f x₂ - f x₁) * (x₃ - x₂)) →
      2 * (M.image Prod.fst).card ≤ M.card →
      False

/-- Near-injective slope regime: strictly more than `M.card / 2` distinct slopes occur in `M`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (X : Finset ℝ) (f : ℝ → ℝ) (M : Finset (ℝ × ℝ)),
      N ≤ X.card →
      12 * M.card ≤ X.card * (X.card - 1) →
      ε * (X.card : ℝ) ^ 2 < (M.card : ℝ) →
      (∀ m c : ℝ, (X.filter (fun x => f x = m * x + c)).card ≤ 4) →
      (∀ mc ∈ M, (X.filter (fun x => f x = mc.1 * x + mc.2)).card = 4) →
      (∀ m : ℝ, 4 * (M.filter (fun mc => mc.1 = m)).card ≤ X.card) →
      (∀ x ∈ X, 3 * (M.filter (fun mc => f x = mc.1 * x + mc.2)).card ≤ X.card - 1) →
      (∀ mc ∈ M, ∃ x₀ x₁ x₂ x₃ : ℝ,
        x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
        X.filter (fun x => f x = mc.1 * x + mc.2) = {x₀, x₁, x₂, x₃} ∧
        (f x₁ - f x₀) / (x₁ - x₀) = mc.1 ∧
        (f x₂ - f x₁) / (x₂ - x₁) = mc.1 ∧
        (f x₃ - f x₂) / (x₃ - x₂) = mc.1 ∧
        (f x₂ - f x₁) * (x₁ - x₀) = (f x₁ - f x₀) * (x₂ - x₁) ∧
        (f x₃ - f x₂) * (x₂ - x₁) = (f x₂ - f x₁) * (x₃ - x₂)) →
      M.card < 2 * (M.image Prod.fst).card →
      False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R31.H2 := by
  intro h1 h2
  dsimp only [H1, H2, OMA.R_Erdos101_erdos_101_R31.H2] at h1 h2 ⊢
  intro ε hε0 hε12
  obtain ⟨N1, hN1⟩ := h1 ε hε0 hε12
  obtain ⟨N2, hN2⟩ := h2 ε hε0 hε12
  refine ⟨max N1 N2, ?_⟩
  intro X f M hN hpair hgt hcap hfour hslope hpencil hdiv
  by_cases h : 2 * (M.image Prod.fst).card ≤ M.card
  · exact hN1 X f M ((le_max_left N1 N2).trans hN) hpair hgt hcap hfour hslope hpencil hdiv h
  · exact hN2 X f M ((le_max_right N1 N2).trans hN) hpair hgt hcap hfour hslope hpencil hdiv
      (lt_of_not_ge h)

end OMA.R_Erdos101_erdos_101_R31_H2_R1
