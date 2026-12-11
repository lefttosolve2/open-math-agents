import OMAReductions.R_OeisA24356_conjecture_R1

-- Reduction OeisA24356.conjecture.R1.H2.R3 of step OeisA24356.conjecture.R1.H2
-- Credit: @zim07

/-! Split the uniqueness step by range. The orders up to 360 are a finite computation (one modular
column-elimination certificate covers every leading block of order 5 to 360 at once, and the orders
below 4 are direct); the orders above 360 remain the open part. -/

namespace OMA.R_OeisA24356_conjecture_R1_H2_R3

/-- No order up to 360 other than 4 gives a zero Hankel determinant of primes (a finite check). -/
def H1 : Prop := ∀ n : ℕ, n ≤ 360 → OeisA24356.a n = 0 → n = 4

/-- No order above 360 gives a zero Hankel determinant of primes (the open tail). -/
def H2 : Prop := ∀ n : ℕ, 360 < n → OeisA24356.a n = 0 → n = 4

theorem main : H1 → H2 → OMA.R_OeisA24356_conjecture_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 360
  · exact h1 n hle hn
  · exact h2 n (by omega) hn

end OMA.R_OeisA24356_conjecture_R1_H2_R3
