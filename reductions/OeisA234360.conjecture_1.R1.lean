import FormalConjectures.OEIS.«234360»

/-!
# OeisA234360.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 73, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 73.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA234360_conjecture_1_R1

/-- The finite range n ≤ 73. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 73 → 0 < OeisA234360.a n

/-- The open part: n > 73. -/
def H2 : Prop :=
  ∀ n : ℕ, 73 < n → 0 < OeisA234360.a n

theorem main : H1 → H2 → type_of% @OeisA234360.conjecture_1 := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 73 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA234360_conjecture_1_R1
