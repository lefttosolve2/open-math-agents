import OMAStatements.S_mo_400936

-- Reduction mo-400936.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_400936_R1

open OMA.S_mo_400936

def H1 : Prop := (∀ (μ : Measure Pair) [IsProbabilityMeasure μ],
      ((∀ (ν : Measure S) [IsProbabilityMeasure ν], 0 ≤ sharedCov (ν.prod μ) lap) ↔
        ∀ t, 0 ≤ pairCov μ (lap t) (lap t)) ∧
      ((∀ (ν : Measure S) [IsProbabilityMeasure ν], 0 ≤ sharedCov (ν.prod μ) addExp) ↔
        0 ≤ pairCov μ (lap 1) (lap 1)))

def H2 : Prop := (∃ μ : Measure Pair, IsProbabilityMeasure μ ∧ ¬ PQD μ ∧
      ∀ t, pairCov μ (lap t) (lap t) = 0)

def H3 : Prop := (∀ (ρ : Measure Triple) [IsProbabilityMeasure ρ],
      covarianceLower ρ lap (fun x => (x:ℝ)) ≤ 2*sharedCov ρ lap ∧
      covarianceLower ρ addExp (fun _ => 1) ≤ 2*sharedCov ρ addExp)

def H4 : Prop := (∃ ρ : Measure Triple, IsProbabilityMeasure ρ ∧
      0 < cov ρ firstValue firstValue ∧ 0 < cov ρ secondValue secondValue ∧ pearson ρ = 1 ∧
      sharedCov ρ lap < 0 ∧ sharedCov ρ addExp < 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_400936.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_400936_R1
