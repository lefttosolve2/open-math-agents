import FormalConjectures.OEIS.«208425»

/-!
# OeisA208425.conjecture_2: split off the finite range

H1 is the conjecture for p ≤ 50, which is a finite computation (checked with explicit
witnesses). H2 is the open part, p > 50.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA208425_conjecture_2_R1

/-- The finite range p ≤ 50. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 1 → p ≤ 50 → (∑ k ∈ Finset.range p, OeisA208425.a k) % (p ^ 2) =
      ((2 * (p - 1) / 3).choose ((p - 1) / 3)) % (p ^ 2)

/-- The open part: p > 50. -/
def H2 : Prop :=
  ∀ p : ℕ, 50 < p → (∑ k ∈ Finset.range p, OeisA208425.a k) % (p ^ 2) =
      ((2 * (p - 1) / 3).choose ((p - 1) / 3)) % (p ^ 2)

theorem main : H1 → H2 → type_of% @OeisA208425.conjecture_2 := by
  intro h1 h2 p hy0 hy1
  rcases Nat.lt_or_ge 50 p with hN | hN
  · exact h2 p hN
  · exact h1 p hy0 hy1 hN

end OMA.R_OeisA208425_conjecture_2_R1
