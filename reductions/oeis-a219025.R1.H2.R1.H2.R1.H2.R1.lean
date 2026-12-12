import OMAReductions.R_oeis_a219025_R1_H2_R1_H2_R1

/-!
# oeis-a219025.R1.H2.R1.H2.R1.H2 — witness certificates for 5151 through 21534

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a219025_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 5151 ≤ n → n ≤ 21534 → ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p)

def H2 : Prop := ∀ n : ℕ, 21534 < n → ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p)

theorem main : H1 → H2 → OMA.R_oeis_a219025_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0 h1

  by_cases hs : n ≤ 21534
  · exact h₁ n (by omega) hs
  exact h₂ n (by omega)

end OMA.R_oeis_a219025_R1_H2_R1_H2_R1_H2_R1
