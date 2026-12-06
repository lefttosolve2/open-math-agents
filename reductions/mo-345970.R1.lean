import OMAStatements.S_mo_345970

-- Reduction mo-345970.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_345970_R1

open OMA.S_mo_345970

def H1 : Prop := (∀ k : ℕ,
      (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
        if i + j = k then bernoulliHalf i * bernoulliHalf j else 0)
        = binomPMF 2 (1 / 2) k)

def H2 : Prop := (∀ k : ℕ,
      (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
        if i * j = k then bernoulliHalf i * bernoulliHalf j else 0)
        = binomPMF 1 (1 / 4) k)

def H3 : Prop := (∑' k : ℕ, bernoulliHalf k = 1)

def H4 : Prop := (∀ k : ℕ, 0 ≤ bernoulliHalf k) ∧ (bernoulliHalf 0 = 1 / 2 ∧ bernoulliHalf 1 = 1 / 2) ∧ (binomPMF 1 (1 / 2) = bernoulliHalf)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_345970.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_345970_R1
