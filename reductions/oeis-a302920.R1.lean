import OMAStatements.S_oeis_a302920

/-!
# Reduction oeis-a302920.R1: `p = 2, 3` and odd primes by residue modulo 4

`2^2 = 1^2 + 2·0^2 + 3·2^0` and `3^2 = 1^2 + 2·1^2 + 3·2^1` are settled here. For `p ≥ 5`, `p^2 ≡ 1 (mod 8)`
in both classes, but the representations by `x^2 + 2y^2` of `p^2 - 3·2^z` behave differently according to
whether `p` itself is `≡ 1` or `≡ 3 (mod 4)` (and so whether `p` splits in `ℤ[i]`), so:

* `H1`: primes `p ≡ 1 (mod 4)`;
* `H2`: primes `p ≡ 3 (mod 4)` with `p ≥ 7`.
-/

namespace OMA.R_oeis_a302920_R1

/-- Primes `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p % 4 = 1 → ∃ x y z : ℕ, x ^ 2 + 2 * y ^ 2 + 3 * 2 ^ z = p ^ 2

/-- Primes `p ≡ 3 (mod 4)`, `p ≥ 7`. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 7 ≤ p → p % 4 = 3 → ∃ x y z : ℕ, x ^ 2 + 2 * y ^ 2 + 3 * 2 ^ z = p ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a302920.main := by
  intro h1 h2 p hp
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact ⟨1, 0, 0, by norm_num⟩
  · have h2p := hp.two_le
    rcases (by omega : p % 4 = 1 ∨ p = 3 ∨ (7 ≤ p ∧ p % 4 = 3)) with h | rfl | ⟨a, b⟩
    · exact h1 p hp h
    · exact ⟨1, 1, 1, by norm_num⟩
    · exact h2 p hp a b

end OMA.R_oeis_a302920_R1
