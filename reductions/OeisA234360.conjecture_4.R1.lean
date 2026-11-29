import FormalConjectures.OEIS.«234360»

/-!
# OeisA234360.conjecture_4: split off the finite range

H1 is the conjecture for n ≤ 79, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 79.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA234360_conjecture_4_R1

/-- The finite range n ≤ 79. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 79 → ∃ k, 0 < k ∧ k < n ∧ ∃ p : ℕ, p.Prime ∧ (p + 1) ^ 2 = k ^ 2 * (k + 1) ^ (n - k).totient

/-- The open part: n > 79. -/
def H2 : Prop :=
  ∀ n : ℕ, 79 < n → ∃ k, 0 < k ∧ k < n ∧ ∃ p : ℕ, p.Prime ∧ (p + 1) ^ 2 = k ^ 2 * (k + 1) ^ (n - k).totient

theorem main : H1 → H2 → type_of% @OeisA234360.conjecture_4 := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 79 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA234360_conjecture_4_R1
