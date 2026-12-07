import OMAStatements.S_mo_453553

-- Reduction mo-453553.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_453553_R1

open OMA.S_mo_453553

def H1 : Prop := ∀ n : ℕ, 0 < n →
    Tendsto (fun L : ℕ => ∑ k ∈ Finset.range L, survival n k) atTop atTop

def H2 : Prop := ∀ n : ℕ, Tendsto (survival n) atTop (𝓝 (escapeSeries n))

def H3 : Prop := ∀ n : ℕ, (n = 1 → escapeSeries n = 1)

def H4 : Prop := ∀ n : ℕ, (n = 2 → escapeSeries n = 0) ∧ (3 ≤ n → escapeSeries n ∈ Set.Ioo 0 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_453553.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_453553_R1
