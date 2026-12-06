import OMAStatements.S_mo_458204

-- Reduction mo-458204.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_458204_R1

open OMA.S_mo_458204

def H1 : Prop := ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ), (∀ i, 0 < x i) →
    (∑ i, x i) / n ≤ univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ x

def H2 : Prop := ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ), univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ x ≤ ∑ i, x i

def H3 : Prop := ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ), univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ x ≤
      ((∑ i, x i) + √(((n : ℝ) - 1) * (n * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2))) / n

def H4 : Prop := ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ), ((∑ i, x i) + √((n * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2) / ((n : ℝ) - 1))) / n ≤
      univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ x

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_458204.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_458204_R1
