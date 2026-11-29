import FormalConjectures.OEIS.«179524»

/-!
# OeisA179524.conjecture4: split off the finite range

H1 is the conjecture for n ≤ 30, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 30.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA179524_conjecture4_R1

/-- The finite range n ≤ 30. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 30 → (n : ℤ) ∣ ∑ k ∈ Finset.range n, ((20 * (k : ℤ) + 17) * OeisA179524.a k)

/-- The open part: n > 30. -/
def H2 : Prop :=
  ∀ n : ℕ, 30 < n → (n : ℤ) ∣ ∑ k ∈ Finset.range n, ((20 * (k : ℤ) + 17) * OeisA179524.a k)

theorem main : H1 → H2 → type_of% @OeisA179524.conjecture4 := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 30 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA179524_conjecture4_R1
