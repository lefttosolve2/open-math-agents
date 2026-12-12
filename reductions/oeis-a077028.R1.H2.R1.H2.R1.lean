import OMAReductions.R_oeis_a077028_R1_H2_R1

/-!
# oeis-a077028.R1.H2.R1.H2 — witness certificates for 1500 through 17883

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a077028_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 1500 ≤ n → n ≤ 17883 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)

def H2 : Prop := ∀ n : ℕ, 17883 < n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a077028_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0 h1 h2 h3 h4 h5

  by_cases hs : n ≤ 17883
  · exact h₁ n (by omega) hs
  exact h₂ n (by omega)

end OMA.R_oeis_a077028_R1_H2_R1_H2_R1
