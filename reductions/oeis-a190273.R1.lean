import OMAStatements.S_oeis_a190273

/-!
# Reduction oeis-a190273.R1: `p = 3` and odd primes by residue modulo 4

The equation `p·p₁ = p₁ + p₂ + 1` says `p₂ = (p - 1)p₁ - 1`. For `p = 3`, `p₁ = 2`, `p₂ = 3` works
(`3·2 = 2 + 3 + 1`, proved here). For larger odd primes, `p - 1` is `≡ 0` or `≡ 2 (mod 4)`, which changes
the residues of `(p - 1)p₁ - 1` that have to be prime, so:

* `H1`: primes `p ≡ 1 (mod 4)`;
* `H2`: primes `p ≡ 3 (mod 4)` with `p ≥ 7`.
-/

namespace OMA.R_oeis_a190273_R1

/-- Primes `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 →
    ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 < p2 ∧ p * p1 = p1 + p2 + 1

/-- Primes `p ≡ 3 (mod 4)`, `p ≥ 7`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 3 →
    ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 < p2 ∧ p * p1 = p1 + p2 + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a190273.main := by
  intro h1 h2 p hp h2p
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  rcases (by omega : p % 4 = 1 ∨ p = 3 ∨ (7 ≤ p ∧ p % 4 = 3)) with h | rfl | ⟨a, b⟩
  · exact h1 p hp h
  · exact ⟨2, 3, Nat.prime_two, Nat.prime_three, by norm_num, by norm_num⟩
  · exact h2 p hp a b

end OMA.R_oeis_a190273_R1
