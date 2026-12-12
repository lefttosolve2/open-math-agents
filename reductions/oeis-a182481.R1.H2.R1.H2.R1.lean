import OMAReductions.R_oeis_a182481_R1_H2_R1

/-!
# oeis-a182481.R1.H2.R1.H2 — witness certificates for 2501 through 4548

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a182481_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 2501 ≤ n → n ≤ 4548 → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

def H2 : Prop := ∀ n : ℕ, 4548 < n → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a182481_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0 h1

  by_cases hs : n ≤ 4548
  · exact h₁ n (by omega) hs
  exact h₂ n (by omega)

end OMA.R_oeis_a182481_R1_H2_R1_H2_R1
