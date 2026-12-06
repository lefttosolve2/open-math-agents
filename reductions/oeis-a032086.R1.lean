import OMAStatements.S_oeis_a032086

-- Reduction oeis-a032086.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a032086_R1

open OMA.S_oeis_a032086

def H1 : Prop := (∀ n : ℕ, 4 < n → a n = 3*a (n-1)+3*a (n-2)-9*a (n-3))

def H2 : Prop := (((1-PowerSeries.C 3*PowerSeries.X)*(1-PowerSeries.C 3*PowerSeries.X^2))*series =
      PowerSeries.C 3*PowerSeries.X - PowerSeries.C 6*PowerSeries.X^2 -
        PowerSeries.C 9*PowerSeries.X^3 + PowerSeries.C 27*PowerSeries.X^4)

def H3 : Prop := (∀ n : ℕ, 2 < n → Even n →
      a n = (2*(3:ℚ)^n - 2*(3:ℚ)^(n/2))/4)

def H4 : Prop := (∀ n : ℕ, 2 < n → Odd n →
      a n = (2*(3:ℚ)^n - 2*(3:ℚ)^((n+1)/2))/4)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a032086.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a032086_R1
