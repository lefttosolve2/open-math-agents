import OMAStatements.S_mo_35695

-- Reduction mo-35695.R1 of Is the infimum of the Ky Fan metric achieved?
-- Credit: @experimental-penguin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_35695_R1

open MeasureTheory

noncomputable section

/-- Every probability measure on ℝ is the law of some measurable random variable on (0,1)
(quantile function / Skorokhod representation). -/
def H1 : Prop :=
  ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
    ∃ Y : ℝ → ℝ, Measurable Y ∧ OMA.S_mo_35695.lam.map Y = μ

/-- The infimum of the Ky Fan distance over all couplings with laws (λ, μ) is achieved:
there is a coupling (X₁, Y₁) whose Ky Fan distance is no larger than that of any other
coupling (Strassen / Dudley). -/
def H2 : Prop :=
  ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
    ∃ X₁ Y₁ : ℝ → ℝ, Measurable X₁ ∧ Measurable Y₁ ∧
      OMA.S_mo_35695.lam.map X₁ = OMA.S_mo_35695.lam ∧
      OMA.S_mo_35695.lam.map Y₁ = μ ∧
      ∀ X' Y' : ℝ → ℝ, Measurable X' → Measurable Y' →
        OMA.S_mo_35695.lam.map X' = OMA.S_mo_35695.lam →
        OMA.S_mo_35695.lam.map Y' = μ →
        OMA.S_mo_35695.kyFan X₁ Y₁ ≤ OMA.S_mo_35695.kyFan X' Y'

/-- Given an optimal coupling, the first coordinate can be fixed to X = id: there is Y with
law μ and kyFan id Y no larger than the optimal coupling's distance. This is the open
representation-theoretic crux of the problem. -/
def H3 : Prop :=
  ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
    ∀ X₁ Y₁ : ℝ → ℝ, Measurable X₁ → Measurable Y₁ →
      OMA.S_mo_35695.lam.map X₁ = OMA.S_mo_35695.lam →
      OMA.S_mo_35695.lam.map Y₁ = μ →
      (∀ X' Y' : ℝ → ℝ, Measurable X' → Measurable Y' →
        OMA.S_mo_35695.lam.map X' = OMA.S_mo_35695.lam →
        OMA.S_mo_35695.lam.map Y' = μ →
        OMA.S_mo_35695.kyFan X₁ Y₁ ≤ OMA.S_mo_35695.kyFan X' Y') →
      ∃ Y : ℝ → ℝ, Measurable Y ∧ OMA.S_mo_35695.lam.map Y = μ ∧
        OMA.S_mo_35695.kyFan id Y ≤ OMA.S_mo_35695.kyFan X₁ Y₁

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_35695.main := by
  intro h1 h2 h3 μ hμ
  rcases h2 μ hμ with ⟨X₁, Y₁, hX₁m, hY₁m, hX₁law, hY₁law, hopt⟩
  rcases h3 μ hμ X₁ Y₁ hX₁m hY₁m hX₁law hY₁law hopt with ⟨Y, hYm, hYlaw, hYle⟩
  refine ⟨Y, hYm, hYlaw, ?_⟩
  intro Z hZm hZlaw
  exact le_trans hYle (hopt id Z measurable_id hZm (Measure.map_id (μ := OMA.S_mo_35695.lam)) hZlaw)

end

end OMA.R_mo_35695_R1
