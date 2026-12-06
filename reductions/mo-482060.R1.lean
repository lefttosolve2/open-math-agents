import OMAStatements.S_mo_482060

-- Reduction mo-482060.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_482060_R1

open OMA.S_mo_482060

def H1 : Prop := LipschitzWith 1 V

def H2 : Prop := curve 0 = 0

def H3 : Prop := (∀ s, HasDerivAt curve (V (curve s)) s)

def H4 : Prop := ContDiff ℝ ⊤ (Function.uncurry F) ∧ (∀ t w, HasDerivAt (F t) (V (F t w)) w ∧
      deriv (fun u => F u w) t + (1 / 2 : ℝ) • deriv (deriv (F t)) w = 0) ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P → ∀ᵐ ω ∂P,
        F 0 (W 0 ω) = curve 0 ∧ ∀ t : ℝ≥0, 0 < t → F t (W t ω) ∉ Set.range curve

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_482060.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_482060_R1
