import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1

/-!
# oeis-a171751.R1.H2.R1.H2.R1.H2.R1.H2 — witness certificates for 3651 through 20034

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 3651 ≤ n → n ≤ 20034 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

def H2 : Prop := ∀ n : ℕ, 20034 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0

  by_cases hs : n ≤ 20034
  · exact h₁ n (by omega) hs
  exact h₂ n (by omega)

end OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1
