import FormalConjectures.OEIS.«241898»

/-!
# OeisA241898.conjecture_2: split off the finite range

H1 is the conjecture for n ≤ 300 (explicit representations), H2 the open part n > 300.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA241898_conjecture_2_R1

/-- The finite range n ≤ 300. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ∃ a b c d : ℕ,
      a ≠ 7 ∧ b ≠ 7 ∧ c ≠ 7 ∧ d ≠ 7 ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n

/-- The open part: n > 300. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ a b c d : ℕ,
      a ≠ 7 ∧ b ≠ 7 ∧ c ≠ 7 ∧ d ≠ 7 ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n

theorem main : H1 → H2 → type_of% @OeisA241898.conjecture_2 := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_OeisA241898_conjecture_2_R1
