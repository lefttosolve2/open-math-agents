import OMAStatements.S_mo_431977

-- Reduction mo-431977.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_431977_R1

open OMA.S_mo_431977

def H1 : Prop := (∀ x, flow 0 x = x)

def H2 : Prop := (∀ s t x, flow (s+t) x = flow t (flow s x))

def H3 : Prop := (∀ ν : ProbabilityMeasure ℝ≥0,
      (∀ t, (ν : Measure ℝ≥0).map (flow t) = ν) ↔ (ν : Measure ℝ≥0) = Measure.dirac 0)

def H4 : Prop := (∀ t x, (law x).map (fun w => w t) = Measure.dirac (flow t x)) ∧ Tendsto (fun t => diracProba (flow t 1)) atTop (𝓝 (diracProba 0)) ∧ (∀ s : ℝ≥0, (law 0).map (fun w t => w (s+t)) = law 0) ∧ (⋃ j, block j) = univ ∧ Pairwise (fun i j => Disjoint (block i) (block j)) ∧ (∀ j, (j : ℝ≥0) ∈ block j ∧ MeasurableSet (event j)) ∧ ¬ Tendsto (fun j => |((law 1) (event j)).toReal - ((law 0) (event j)).toReal|)
      atTop (𝓝 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_431977.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_431977_R1
