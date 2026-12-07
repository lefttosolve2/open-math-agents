import OMAStatements.S_mo_191601

-- Reduction mo-191601.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_191601_R1

open OMA.S_mo_191601

def H1 : Prop := ∀ n k : ℕ, 0 < n →
      (∑ i ∈ Finset.range (k * n + 1), (X : ℤ[X]) ^ i) =
          ∏ d ∈ (k * n + 1).divisors.erase 1, cyclotomic d ℤ

def H2 : Prop := ∀ n k : ℕ, (∀ m : ℕ, 0 ≤ (∑ i ∈ Finset.range (k * n + 1), (X : ℤ[X]) ^ i).coeff m)

def H3 : Prop := ∀ n k : ℕ, ∀ z : ℂ, z ^ n = 1 →
          aeval z (∑ i ∈ Finset.range (k * n + 1), (X : ℤ[X]) ^ i) =
            if z = 1 then ((k * n + 1 : ℕ) : ℂ) else 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_191601.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_mo_191601_R1
