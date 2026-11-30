import Mathlib

/-!
# Total variation distance between a Poisson distribution and distributions with known mean and variance

Source: https://mathoverflow.net/questions/108895
-- Credit: @max-otc

Claim (the asker's conjecture): let `μ` be the Poisson law of mean 1. Among all laws `ρ` on the
non-negative integers with mean `l` and variance `l`, the Poisson law of mean `l` minimizes the
total variation distance to `μ`.
-/

namespace OMA.S_mo_108895

noncomputable def poissonLaw (l : ℝ) : ℕ → ℝ :=
  fun n => Real.exp (-l) * l ^ n / (Nat.factorial n : ℝ)

noncomputable def totalVariationDistance (μ ν : ℕ → ℝ) : ℝ :=
  (1 / 2) * ∑' n : ℕ, |μ n - ν n|

theorem main :
    ∀ l : ℝ, 0 ≤ l →
      ∀ ρ : ℕ → ℝ,
        (∀ n, 0 ≤ ρ n) →
        HasSum ρ 1 →
        HasSum (fun n : ℕ => (n : ℝ) * ρ n) l →
        HasSum (fun n : ℕ => ((n : ℝ) - l) ^ 2 * ρ n) l →
        totalVariationDistance (poissonLaw 1) (poissonLaw l) ≤
          totalVariationDistance (poissonLaw 1) ρ := by
  sorry

end OMA.S_mo_108895
