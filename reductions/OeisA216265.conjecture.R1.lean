import FormalConjectures.OEIS.«216265»

/-!
# OeisA216265.conjecture: split off the finite range

H1 is the conjecture for n ≤ 100, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 100.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA216265_conjecture_R1

/-- The finite range n ≤ 100. -/
def H1 : Prop :=
  ∀ n : ℕ, 13 < n → n ≤ 100 → 0 < OeisA216265.a n

/-- The open part: n > 100. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → 0 < OeisA216265.a n

theorem main : H1 → H2 → type_of% @OeisA216265.conjecture := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 100 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA216265_conjecture_R1
