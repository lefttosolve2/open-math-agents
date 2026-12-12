import OMAReductions.R_oeis_a240233_R1_H2_R1

/-!
# oeis-a240233.R1.H2.R1.H2 — witness certificates for 3001 through 19384

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a240233_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 3001 ≤ n → n ≤ 19384 → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)

def H2 : Prop := ∀ n : ℕ, 19384 < n → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)

theorem main : H1 → H2 → OMA.R_oeis_a240233_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0 h1 h2

  by_cases hs : n ≤ 19384
  · exact h₁ n (by omega) hs
  exact h₂ n (by omega)

end OMA.R_oeis_a240233_R1_H2_R1_H2_R1
