import OMAStatements.S_oeis_a229927

/-! Reduction of A229927 (for n at least 1 some k at least n makes (4^n - 1) 2^k - 1 prime) to the finite range n at most 7 and the open tail n greater than 7. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a229927_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 7 → 1 ≤ n → ∃ k : ℕ, n ≤ k ∧ ((4 ^ n - 1) * 2 ^ k - 1).Prime

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 7 < n → 1 ≤ n → ∃ k : ℕ, n ≤ k ∧ ((4 ^ n - 1) * 2 ^ k - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229927.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 7 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a229927_R1
