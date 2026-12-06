import OMAStatements.S_oeis_a000182

-- Reduction oeis-a000182.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a000182_R1

open OMA.S_oeis_a000182

def H1 : Prop := Periodicity

def H2 : Prop := UnshiftedGauss

def H3 : Prop := ShiftedGauss

def H4 : Prop := (ShiftedGauss → ∀ i : ℕ, 0 < i → ∀ n : ℕ, ∃ z : ℤ,
        PowerSeries.coeff n (shiftedExponential i) = (z : ℚ)) ∧ ContinuedFraction

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a000182.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a000182_R1
