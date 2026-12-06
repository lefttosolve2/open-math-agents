import OMAStatements.S_oeis_a007126

-- Reduction oeis-a007126.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a007126_R1

open OMA.S_oeis_a007126

def H1 : Prop := A007126 1 = 1

def H2 : Prop := (∀ n : ℕ, 2 ≤ n →
      (A007126 n : ℤ) =
        (A000088 (n - 1) : ℤ) -
          ∑ k ∈ Finset.Ico 1 n, (A007126 k : ℤ) * (A002854 (n - k) : ℤ))

def H3 : Prop := ((1 + gfA002854) * gfA007126 = PowerSeries.X * gfA000088)

def H4 : Prop := (∀ N n : ℕ, n ≤ N →
      PowerSeries.coeff n
        ((∏ k ∈ Finset.Icc 1 N,
            ((1 - PowerSeries.X ^ k : PowerSeries ℤ) ^ A158007 k)) *
          gfA007126Shift) =
      PowerSeries.coeff n (1 : PowerSeries ℤ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a007126.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a007126_R1
