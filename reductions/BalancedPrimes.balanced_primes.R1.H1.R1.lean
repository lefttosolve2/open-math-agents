import OMAReductions.R_BalancedPrimes_balanced_primes_R1

-- Reduction BalancedPrimes.balanced_primes.R1.H1.R1 of step BalancedPrimes.balanced_primes.R1.H1
-- Credit: @Oceanswave

/-!
# Admissible Mod-30 Residue Filtering for Gap-Six Prime Triples (`BalancedPrimes`)

Every prime triple `(p, p + 6, p + 12)` with `p ≥ 8` (`k ≥ 3`) must avoid multiples of `2`, `3`,
and `5` across all three entries, restricting `p % 30` to the four admissible residue classes
`{1, 7, 11, 17}`. Adding this mod-30 filter and raising the dyadic index floor to `max K 3`
preserves all triples in `[2 ^ k, 2 ^ (k + 1))` for `k ≥ 3`.
-/

namespace OMA.R_BalancedPrimes_balanced_primes_R1_H1_R1

def H1 : Prop :=
  (∀ B K : ℕ, ∃ k ≥ max K 3, B * 2 ^ k ≤ k ^ 4 *
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun p => (p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 17) ∧
        Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12))).card) →
  (∀ B K : ℕ, ∃ k ≥ K, B * 2 ^ k ≤ k ^ 4 *
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun p => Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12))).card)

def H2 : Prop :=
  ∀ B K : ℕ, ∃ k ≥ max K 3, B * 2 ^ k ≤ k ^ 4 *
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun p => (p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 17) ∧
        Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12))).card

theorem main : H1 → H2 → OMA.R_BalancedPrimes_balanced_primes_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_BalancedPrimes_balanced_primes_R1_H1_R1
