import OMAStatements.S_oeis_a322099
-- Credit: @JadynSopha with OpenAI Codex. Split into direct cases and progressions of step 2688.
open OMA.S_oeis_a322099
namespace OMA.R_oeis_a322099_R2
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n < 3300 → ∃ f : Equiv.Perm (Fin n),
    value f 0 < value f (n - 1) ∧
    ∑ k ∈ Finset.range (n - 1),
      (1 : ℚ) / ((value f k : ℚ) ^ 2 - (value f (k + 1) : ℚ) ^ 2) = 0
def H2 : Prop := ∀ n : ℕ, 3300 ≤ n → 3300 ≤ (3300 + (n-3300)%2688) → (3300 + (n-3300)%2688) < 5988 → ∃ f : Equiv.Perm (Fin n),
    value f 0 < value f (n - 1) ∧
    ∑ k ∈ Finset.range (n - 1),
      (1 : ℚ) / ((value f k : ℚ) ^ 2 - (value f (k + 1) : ℚ) ^ 2) = 0
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322099.main := by
  intro h1 h2 n hn
  by_cases h : n < 3300
  · exact h1 n (by omega) h
  · exact h2 n (by omega) (by omega) (by omega)
end OMA.R_oeis_a322099_R2
