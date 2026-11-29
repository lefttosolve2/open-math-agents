import FormalConjectures.OEIS.«234809»

/-!
# OeisA234809.conjecture: split off the finite range

H1 is the conjecture for n ≤ 120, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 120.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA234809_conjecture_R1

/-- The finite range n ≤ 120. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 120 → 0 < OeisA234809.a n

/-- The open part: n > 120. -/
def H2 : Prop :=
  ∀ n : ℕ, 120 < n → 0 < OeisA234809.a n

theorem main : H1 → H2 → type_of% @OeisA234809.conjecture := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 120 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA234809_conjecture_R1
