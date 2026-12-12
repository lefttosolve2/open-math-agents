import OMAStatements.S_oeis_a166246

/-!
# Reduction oeis-a166246.R1: Sylvester's conjecture, one residue class modulo 9 at a time

Sylvester's conjecture for primes `p ≡ 4, 7, 8 (mod 9)` is treated class by class in the literature:
the classes `4, 7` and `8` modulo 9 have different 3-Selmer behaviour (and different status: Elkies' announced
proof via Heegner points covers `p ≡ 4, 7 (mod 9)`), so:

* `H1`: `p ≡ 4 (mod 9)`;
* `H2`: `p ≡ 7 (mod 9)`;
* `H3`: `p ≡ 8 (mod 9)`.
-/

namespace OMA.R_oeis_a166246_R1

/-- `p ≡ 4 (mod 9)`. -/
def H1 : Prop := ∀ p : ℕ, Nat.Prime p → p % 9 = 4 → ∃ x y : ℚ, x ^ 3 + y ^ 3 = (p : ℚ)

/-- `p ≡ 7 (mod 9)`. -/
def H2 : Prop := ∀ p : ℕ, Nat.Prime p → p % 9 = 7 → ∃ x y : ℚ, x ^ 3 + y ^ 3 = (p : ℚ)

/-- `p ≡ 8 (mod 9)`. -/
def H3 : Prop := ∀ p : ℕ, Nat.Prime p → p % 9 = 8 → ∃ x y : ℚ, x ^ 3 + y ^ 3 = (p : ℚ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a166246.main := by
  intro h1 h2 h3 p hp h
  rcases h with h | h | h
  · exact h1 p hp h
  · exact h2 p hp h
  · exact h3 p hp h

end OMA.R_oeis_a166246_R1
