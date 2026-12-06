import OMAStatements.S_mo_435416

-- Reduction mo-435416.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_435416_R1

open OMA.S_mo_435416

def H1 : Prop := ∀ n k : ℕ, k < n →
    (∀ p : ℝ, 0 < p → p ≤ 1 →
      0 < sourceDenominator n k p ∧
      lowerBound n k + (upperBound k - lowerBound n k) * mass n p (k+1) /
        sourceDenominator n k p ≤ sourceRatio n k p ∧
      sourceRatio n k p ≤ upperBound k - (upperBound k - lowerBound n k) *
        ((n-k : ℕ) : ℝ) * p^n / sourceDenominator n k p)

def H2 : Prop := ∀ n k : ℕ, (∀ p q : ℝ, 0 < k → k+1 < n → 0 < p → p < q → q ≤ 1 →
      sourceRatio n k q < sourceRatio n k p)

def H3 : Prop := ∀ n k : ℕ, Filter.Tendsto (sourceRatio n k) (𝓝[>] (0:ℝ)) (𝓝 (upperBound k))

def H4 : Prop := ∀ n k : ℕ, Filter.Tendsto (sourceRatio n k) (𝓝[<] (1:ℝ)) (𝓝 (lowerBound n k))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_435416.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_435416_R1
