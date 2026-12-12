import OMAReductions.R_oeis_a219923_R1_H2_R1

/-!
# oeis-a219923.R1.H2.R1.H2 — witness certificates for 1774 through 5869

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a219923_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 1774 ≤ n → n ≤ 5869 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime

def H2 : Prop := ∀ n : ℕ, 5869 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a219923_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0 h1

  by_cases hs : n ≤ 5869
  · exact h₁ n (by omega) hs
  exact h₂ n (by omega)

end OMA.R_oeis_a219923_R1_H2_R1_H2_R1
