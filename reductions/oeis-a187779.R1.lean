import OMAStatements.S_oeis_a187779

/-!
# Reduction oeis-a187779.R1: the odd gap and even gaps by residue mod 4

The only odd gap `d = 1` occurs at `(2, 3)` (proved here). Positive even gaps split by `d mod 4`:
gaps `d ≡ 2 (mod 4)` join primes in opposite classes mod 4, while gaps `d ≡ 0 (mod 4)` join primes in the
same class, so the two families are attacked separately:

* `H1`: every gap `d ≡ 0 (mod 4)`, `d > 0`, occurs between consecutive primes;
* `H2`: every gap `d ≡ 2 (mod 4)` occurs between consecutive primes.
-/

namespace OMA.R_oeis_a187779_R1

/-- Gaps divisible by 4. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d % 4 = 0 → ∃ n : ℕ, Nat.nth Nat.Prime (n + 1) = Nat.nth Nat.Prime n + d

/-- Gaps congruent to 2 modulo 4. -/
def H2 : Prop :=
  ∀ d : ℕ, d % 4 = 2 → ∃ n : ℕ, Nat.nth Nat.Prime (n + 1) = Nat.nth Nat.Prime n + d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a187779.main := by
  intro h1 h2 d hd
  rcases hd with rfl | ⟨hpos, ⟨m, rfl⟩⟩
  · exact ⟨0, by simp [Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two]⟩
  · rcases (by omega : (m + m) % 4 = 0 ∨ (m + m) % 4 = 2) with h | h
    · exact h1 (m + m) hpos h
    · exact h2 (m + m) h

end OMA.R_oeis_a187779_R1
