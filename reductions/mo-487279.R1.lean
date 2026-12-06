import OMAStatements.S_mo_487279

-- Reduction mo-487279.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_487279_R1

open OMA.S_mo_487279

def H1 : Prop := IsProbabilityMeasure law

def H2 : Prop := TendstoInMeasure law averages atTop gcdMean

def H3 : Prop := Measure.map gcdMean law = Measure.sum (fun i => weight i • Measure.dirac (gcdMean i))

def H4 : Prop := Integrable gcdMean law ∧ (∫ i, gcdMean i ∂law) = mean ∧ Integrable (fun i => (gcdMean i - mean) ^ 2) law ∧ (∫ i, (gcdMean i - mean) ^ 2 ∂law) =
      ∑' i, (weight i).toReal * (gcdMean i - mean) ^ 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_487279.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_487279_R1
