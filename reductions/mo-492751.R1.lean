import OMAStatements.S_mo_492751

-- Reduction mo-492751.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_492751_R1

open OMA.S_mo_492751

def H1 : Prop := ∀ (n N : ℕ), 0 < n → n ≤ N → ∀ (u : Vec n), (∑ i, (u i)^2) = 1 →
    (n : ℝ≥0∞) * ((N-n-1 : ℕ) : ℝ≥0∞)⁻¹ ≤ expected N u

def H2 : Prop := ∀ (n N : ℕ), expected N u ≤ (n : ℝ≥0∞) * (N-n+1 : ℕ) * ((N-n-1 : ℕ) : ℝ≥0∞)⁻¹

def H3 : Prop := ∀ (n N : ℕ), (expected N u < ⊤ ↔ n+2 ≤ N)

def H4 : Prop := ∀ (n N : ℕ), ∀ v : Vec n, (∑ i, (v i)^2) = 1 → expected N u = expected N v

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_492751.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_492751_R1
