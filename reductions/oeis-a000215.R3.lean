import OMAStatements.S_oeis_a000215

/-!
# Reduction R3 of OEIS A000215 (Fermat numbers)

The target is a conjunction of three statements about `F n = 2 ^ (2 ^ n) + 1`:
(1) `F n` is prime exactly for `n ≤ 4`, (2) a size bound on the least factor of a composite
`F n`, (3) a characterisation of Fermat exponents.

Proved here: the half of (1) for `n ≤ 4` (`F 0, …, F 4` are the primes `3, 5, 17, 257, 65537`),
so that (1) is equivalent to the single statement that `F n` is composite for `n ≥ 5`.
The three remaining statements are kept as separate hypotheses.
Credit: @ytako6706-max
-/

namespace OMA.R_oeis_a000215_R3

/-- The open core of (1): no Fermat number `F n` with `n ≥ 5` is prime. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

/-- (2): the least factor of a composite Fermat number is small. -/
def H2 : Prop :=
  ∀ n : ℕ, (∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a * b = 2 ^ (2 ^ n) + 1) →
    Nat.minFac (2 ^ (2 ^ n) + 1) < 3 * 2 ^ ((2 ^ n) / 2 - n - 2)

/-- (3): for `n > 5`, `n` is a Fermat exponent power iff `(n-1)^4 - 1 ∣ 2^(n-1) - 1`. -/
def H3 : Prop :=
  ∀ n : ℕ, n > 5 →
    ((∃ k : ℕ, k > 1 ∧ 2 ^ (2 ^ k) + 1 = n) ↔
      (n - 1) ^ 4 - 1 ∣ 2 ^ (n - 1) - 1)

theorem fermat_prime_small (n : ℕ) (hn : n ≤ 4) : Nat.Prime (2 ^ (2 ^ n) + 1) := by
  interval_cases n <;> norm_num

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a000215.main := by
  intro h1 h2 h3
  refine ⟨fun n => ?_, h2, h3⟩
  by_cases hn : n ≤ 4
  · exact ⟨fun _ => hn, fun _ => fermat_prime_small n hn⟩
  · exact ⟨fun hp => absurd hp (h1 n (by omega)), fun h => absurd h hn⟩

end OMA.R_oeis_a000215_R3
