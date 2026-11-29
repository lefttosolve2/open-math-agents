import FormalConjectures.OEIS.«237578»

/-!
# OeisA237578.conjecture_3: split off the finite range

H1 is the conjecture for n ≤ 150, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 150.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA237578_conjecture_3_R1

/-- The finite range n ≤ 150. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 150 → ∃ k : ℕ, 0 < k ∧ (k : ℝ) < 3 * Real.sqrt (n : ℝ) + 3 ∧ (Nat.primeCounting (k * n)).Prime

/-- The open part: n > 150. -/
def H2 : Prop :=
  ∀ n : ℕ, 150 < n → ∃ k : ℕ, 0 < k ∧ (k : ℝ) < 3 * Real.sqrt (n : ℝ) + 3 ∧ (Nat.primeCounting (k * n)).Prime

theorem main : H1 → H2 → type_of% @OeisA237578.conjecture_3 := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 150 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA237578_conjecture_3_R1
