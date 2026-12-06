import OMAStatements.S_mo_404545

-- Reduction mo-404545.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_404545_R1

open OMA.S_mo_404545

def H1 : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F

def H2 : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P

def H3 : Prop := Function.LeftInverse P F

def H4 : Prop := (0 : G) ∈ Set.range F ∧ (∃ p ∈ Set.range F, p + p ∉ Set.range F) ∧ (∀ q : H,
      Module.finrank ℝ (Sigma₁ (F q)) = 2 ∧
      Module.finrank ℝ (Sigma₂ (F q)) = 2 ∧
      Sigma₁ (F q) ⊓ Sigma₂ (F q) = ⊥ ∧
      LinearMap.range (fderiv ℝ F q).toLinearMap =
        Sigma₁ (F q) ⊔ Sigma₂ (F q) ∧
      (∀ u ∈ Sigma₁ (F q), ∀ v ∈ Sigma₂ (F q), dot u v = 0)) ∧ (∀ γ : ℝ → G,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.range F) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        derivWithin γ (Set.Icc (0 : ℝ) 1) t ∈ Sigma₂ (γ t)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Sigma₁ (γ t) = Sigma₁ 0) ∧ (∀ γ : ℝ → G,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.range F) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        derivWithin γ (Set.Icc (0 : ℝ) 1) t ∈ Sigma₁ (γ t)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Sigma₂ (γ t) = Sigma₂ 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_404545.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_404545_R1
