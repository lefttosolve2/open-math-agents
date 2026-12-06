import OMAStatements.S_mo_345052

-- Reduction mo-345052.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_345052_R1

open OMA.S_mo_345052

def H1 : Prop := (∀ p : ℕ, p.Prime → ∀ L : ℝ,
      (∀ s : ℝ, (p : ℝ) ^ (-s) = Real.exp (-s * L)) ↔ L = Real.log p)

def H2 : Prop := (∀ n p : ℕ, p.Prime → 1 ≤ n → 10 ^ (n - 1) ≤ p → p < 10 ^ n →
      ((n : ℝ) - 1) * Real.log 10 ≤ Real.log p ∧ Real.log p < (n : ℝ) * Real.log 10)

def H3 : Prop := (2.30 : ℝ) < Real.log 10

def H4 : Prop := Real.log 10 < (2.35 : ℝ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_345052.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_345052_R1
