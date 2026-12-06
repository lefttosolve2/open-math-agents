import OMAStatements.S_oeis_a019429

-- Reduction oeis-a019429.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a019429_R1

open OMA.S_oeis_a019429

def H1 : Prop := cfCoeff (Real.tan (1 / 6)) 0 = 0

def H2 : Prop := cfCoeff (Real.tan (1 / 6)) 1 = 5

def H3 : Prop := (∀ n : ℕ, 1 ≤ n → cfCoeff (Real.tan (1 / 6)) (2 * n) = 1)

def H4 : Prop := (∀ n : ℕ, 1 ≤ n → cfCoeff (Real.tan (1 / 6)) (2 * n + 1) = 12 * (n : ℤ) + 4) ∧ (∀ n : ℕ, 2 ≤ n →
      2 * cfCoeff (Real.tan (1 / 6)) n =
        -1 + 3 * (-1 : ℤ) ^ n - 6 * (-1 + (-1 : ℤ) ^ n) * (n : ℤ)) ∧ (∀ n : ℕ, 6 ≤ n →
      cfCoeff (Real.tan (1 / 6)) n =
        2 * cfCoeff (Real.tan (1 / 6)) (n - 2) - cfCoeff (Real.tan (1 / 6)) (n - 4))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a019429.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a019429_R1
