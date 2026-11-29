import FormalConjectures.OEIS.«262446»

/-!
# OeisA262446.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 50, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 50.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA262446_conjecture_1_R1

/-- The finite range n ≤ 50. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 50 → 0 < OeisA262446.a n

/-- The open part: n > 50. -/
def H2 : Prop :=
  ∀ n : ℕ, 50 < n → 0 < OeisA262446.a n

theorem main : H1 → H2 → type_of% @OeisA262446.conjecture_1 := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 50 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA262446_conjecture_1_R1
