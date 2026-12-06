import OMAStatements.S_mo_275752

-- Reduction mo-275752.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_275752_R1

open OMA.S_mo_275752

def H1 : Prop := ∀ n : ℕ, (∀ (C : Covariance n), C.PosDef → ∀ m : Missing n, ∀ t : ℝ,
      (maskLMI C m t).PosSemidef ↔ t ≤ maskRisk C m)

def H2 : Prop := ∀ n : ℕ, (∀ (law : Missing n → ℝ), (∀ m, 0 ≤ law m) →
      ∀ (C : Covariance n) (t : Missing n → ℝ), feasible C t →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let D := (1-ε) • C + ε • (1 : Covariance n)
      D.PosDef ∧ isCorrelation D ∧
        (1-ε) * expectation law t + ε * expectation law (fun m ↦ m.card) ≤ risk law D)

def H3 : Prop := ∀ n : ℕ, (∀ (law : Missing n → ℝ), (∀ m, 0 ≤ law m) → ∀ U : ℝ,
      (∀ C : Covariance n, C.PosDef → isCorrelation C → risk law C ≤ U) ↔
      (∀ (C : Covariance n) (t : Missing n → ℝ), feasible C t → expectation law t ≤ U))

def H4 : Prop := ∀ n : ℕ, (∀ C : Covariance n, maskRisk C ∅ = 0) ∧ (∑ m, together m = 1) ∧ (∑ m, apart m = 1) ∧ (∀ i, marginal together i = marginal apart i) ∧ (∀ C : Covariance 2, C.PosDef → isCorrelation C →
      risk together C = 1 + C 0 1 ∧ risk apart C = 1 - (C 0 1)^2) ∧ IsLUB {v : ℝ | ∃ C : Covariance 2, C.PosDef ∧ isCorrelation C ∧ v = risk together C} 2 ∧ IsGreatest {v : ℝ | ∃ C : Covariance 2, C.PosDef ∧ isCorrelation C ∧ v = risk apart C} 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_275752.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_275752_R1
