import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1

/-!
# Split prime divisors outside `1 + 2 ^ v₂(n)` by parity, multiplicity, and residue mod 4

For a unitary perfect number `n` with two-adic valuation `a = padicValNat 2 n`,
every prime `p ∈ n.primeFactors \ (1 + 2 ^ a).primeFactors` satisfies `1 ≤ n.factorization p`
and falls into one of four disjoint classes:
- `p = 2`, which contributes at most `1` prime.
- `p` odd with `n.factorization p = 1` and `p % 4 = 1` (singly-even unitary Euler factor `1 + p`),
  bounded by `H1`.
- `p` odd with `n.factorization p = 1` and `p % 4 = 3` (doubly-even unitary Euler factor `1 + p`),
  bounded by `H2`.
- `p` odd with `2 ≤ n.factorization p` (proper odd prime-power unitary divisor `p ^ e`),
  bounded by `H3`.

Summing the four bounds gives a uniform bound `1 + K₁ + K₂ + K₃` on the total count
`(n.primeFactors \ (1 + 2 ^ padicValNat 2 n).primeFactors).card`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1

open Finset

private lemma primeFactors_sdiff_card_le (n : ℕ) (S : Finset ℕ) :
    (n.primeFactors \ S).card ≤
      1 +
      ((n.primeFactors \ S).filter (fun p => n.factorization p = 1 ∧ p % 4 = 1)).card +
      ((n.primeFactors \ S).filter (fun p => n.factorization p = 1 ∧ p % 4 = 3)).card +
      ((n.primeFactors \ S).filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)).card := by
  let T := n.primeFactors \ S
  let A := T.filter (fun p => n.factorization p = 1 ∧ p % 4 = 1)
  let B := T.filter (fun p => n.factorization p = 1 ∧ p % 4 = 3)
  let C := T.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
  have hsub : T ⊆ ({2} ∪ A) ∪ (B ∪ C) := by
    intro p hp
    have hmem : p ∈ n.primeFactors := (mem_sdiff.mp hp).1
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hmem
    have hne0 : n ≠ 0 := by
      intro h0
      subst h0
      simp at hmem
    have hpos : 0 < n.factorization p := hprime.factorization_pos_of_dvd hne0 hdvd
    by_cases h2 : p = 2
    · exact mem_union_left _ (mem_union_left _ (by simp [h2]))
    · by_cases h1 : n.factorization p = 1
      · have hodd : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left h2
        have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hmod4 with h41 | h43
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, h1, h41⟩))
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp, h1, h43⟩))
      · have hge2 : 2 ≤ n.factorization p := by omega
        exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp, h2, hge2⟩))
  have hcard : T.card ≤ (({2} ∪ A) ∪ (B ∪ C)).card := card_le_card hsub
  have hu1 : (({2} ∪ A) ∪ (B ∪ C)).card ≤ ({2} ∪ A).card + (B ∪ C).card := card_union_le _ _
  have hu2 : ({2} ∪ A).card ≤ ({2} : Finset ℕ).card + A.card := card_union_le _ _
  have hu3 : (B ∪ C).card ≤ B.card + C.card := card_union_le _ _
  have hsing : ({2} : Finset ℕ).card = 1 := card_singleton 2
  change T.card ≤ 1 + A.card + B.card + C.card
  omega

/-- Bound the number of simple primes `p ≡ 1 (mod 4)` dividing `n` but not `1 + 2 ^ v₂(n)`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors \ (1 + 2 ^ padicValNat 2 n).primeFactors).filter
      (fun p => n.factorization p = 1 ∧ p % 4 = 1)).card ≤ K

/-- Bound the number of simple primes `p ≡ 3 (mod 4)` dividing `n` but not `1 + 2 ^ v₂(n)`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors \ (1 + 2 ^ padicValNat 2 n).primeFactors).filter
      (fun p => n.factorization p = 1 ∧ p % 4 = 3)).card ≤ K

/-- Bound the number of odd higher-power prime factors of `n` not dividing `1 + 2 ^ v₂(n)`. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors \ (1 + 2 ^ padicValNat 2 n).primeFactors).filter
      (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1.H1 := by
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩ ⟨K3, hK3⟩
  refine ⟨1 + K1 + K2 + K3, ?_⟩
  intro n hn
  have hsplit := primeFactors_sdiff_card_le n (1 + 2 ^ padicValNat 2 n).primeFactors
  have h1 := hK1 n hn
  have h2 := hK2 n hn
  have h3 := hK3 n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1
