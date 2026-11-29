import FormalConjectures.OEIS.«229969»

/-!
# OeisA229969.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 200, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 200.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA229969_conjecture_1_R1

/-- The finite range n ≤ 200. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 5 → n ≤ 200 → OeisA229969.a n > 0

/-- The open part: n > 200. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → OeisA229969.a n > 0

theorem main : H1 → H2 → type_of% @OeisA229969.conjecture_1 := by
  intro h1 h2 n h0
  rcases Nat.lt_or_ge 200 n with hN | hN
  · exact h2 n hN
  · exact h1 n h0 hN

end OMA.R_OeisA229969_conjecture_1_R1
