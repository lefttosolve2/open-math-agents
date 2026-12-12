import OMAReductions.R_oeis_a002091_R1

/-!
# oeis-a002091.R1.H2 — witness certificates for 301 through 65835

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a002091_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 301 ≤ n → n ≤ 65835 → Odd n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = 2 * p + q

def H2 : Prop := ∀ n : ℕ, 65835 < n → Odd n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = 2 * p + q

theorem main : H1 → H2 → OMA.R_oeis_a002091_R1.H2 := by
  intro h₁ h₂ n h0 h1 h2
  simp only [Nat.odd_iff] at *
  by_cases hs : n ≤ 65835
  · exact h₁ n (by omega) hs (Nat.odd_iff.mpr (by omega))
  exact h₂ n (by omega) (Nat.odd_iff.mpr (by omega))

end OMA.R_oeis_a002091_R1_H2_R1
