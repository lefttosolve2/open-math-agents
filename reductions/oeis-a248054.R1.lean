import OMAStatements.S_oeis_a248054

/-!
# Reduction oeis-a248054.R1

The divisibility `m + n ∣ σ(m^2) + σ(n^2)` is split by the parity of `n`: `σ` of a square is odd, so the right side is
always even, and the two parities of `n` are treated separately:

* `H1`: odd `n`;
* `H2`: even `n`.
-/

namespace OMA.R_oeis_a248054_R1

/-- Odd `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n % 2 = 1 →
    ∃ m : ℕ, 0 < m ∧ (m + n) ∣ ArithmeticFunction.sigma 1 (m ^ 2) + ArithmeticFunction.sigma 1 (n ^ 2)

/-- Even `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n % 2 = 0 →
    ∃ m : ℕ, 0 < m ∧ (m + n) ∣ ArithmeticFunction.sigma 1 (m ^ 2) + ArithmeticFunction.sigma 1 (n ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248054.main := by
  intro h1 h2 n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact h2 n hn h
  · exact h1 n hn h

end OMA.R_oeis_a248054_R1
