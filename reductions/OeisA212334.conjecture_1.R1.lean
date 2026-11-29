import FormalConjectures.OEIS.«212334»

/-!
# OeisA212334.conjecture_1: split off the finite range

H1 is the conjecture for p ≤ 50, which is a finite computation (checked with explicit
witnesses). H2 is the open part, p > 50.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA212334_conjecture_1_R1

/-- The finite range p ≤ 50. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 50 → OeisA212334.a p % (p ^ 5) = 1

/-- The open part: p > 50. -/
def H2 : Prop :=
  ∀ p : ℕ, 50 < p → OeisA212334.a p % (p ^ 5) = 1

theorem main : H1 → H2 → type_of% @OeisA212334.conjecture_1 := by
  intro h1 h2 p hy0 hy1
  rcases Nat.lt_or_ge 50 p with hN | hN
  · exact h2 p hN
  · exact h1 p hy0 hy1 hN

end OMA.R_OeisA212334_conjecture_1_R1
