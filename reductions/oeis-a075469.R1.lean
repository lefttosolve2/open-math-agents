import OMAStatements.S_oeis_a075469

/-!
Reduction of A075469 (for every n at least 2 there is m below n^n with n^n - m and
n^n + m both prime, a Goldbach-type statement for 2 n^n) to the finite range
2 <= n <= 50 and the open tail n > 50.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a075469_R1

/-- The finite range 2 <= n <= 50. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 50 → 2 ≤ n →
  ∃ m : ℕ, m < n ^ n ∧ Nat.Prime (n ^ n - m) ∧ Nat.Prime (n ^ n + m)

/-- The open tail n > 50. -/
def H2 : Prop := ∀ n : ℕ, 50 < n →
  ∃ m : ℕ, m < n ^ n ∧ Nat.Prime (n ^ n - m) ∧ Nat.Prime (n ^ n + m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075469.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 50 n with h | h
  · exact h2 n h
  · exact h1 n h hn

end OMA.R_oeis_a075469_R1
