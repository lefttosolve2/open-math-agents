import OMAStatements.S_mo_293020

-- Reduction mo-293020.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_293020_R1

open OMA.S_mo_293020

def H1 : Prop := (∀ n m k : ℕ, 1 ≤ k → n % 2 ≠ m % 2 → tvDist (coinPMF n) (diePMF m k) = 1)

def H2 : Prop := (∀ n : ℕ, ∑' z : ℤ, (z : ℝ) ^ 2 * coinPMF n z = (n : ℝ))

def H3 : Prop := (∀ m k : ℕ, 1 ≤ k →
      ∑' z : ℤ, (z : ℝ) ^ 2 * diePMF m k z = (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3)

def H4 : Prop := (∃ C : ℝ, 0 < C ∧ ∀ m k n : ℕ, 1 ≤ m → 1 ≤ k → n % 2 = m % 2 →
      |(n : ℝ) - (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3| ≤ (4 * (k : ℝ) ^ 2 - 1) / 3 →
      tvDist (coinPMF n) (diePMF m k) ≤ C / Real.sqrt (m : ℝ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_293020.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_293020_R1
