import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R3.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R3.H3
-- Credit: @tsik2011-dev

/-!
# Odd-prime 2-adic budget instantiation and simple-prime existence dichotomy for R2.H1.R3.H3

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R3.H3` by instantiating the `H2` odd-prime
count budget on `n` via `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.

Proved unconditionally before `def H1`:
- `odd_prime_card_budget`: `(n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1` and
  `S ⊆ n.primeFactors.erase 2` (so in particular `S.card ≤ padicValNat 2 n + 1`).

This splits `H3` cleanly on whether `S = n.primeFactors.erase 2` (purely repeated odd primes):
- `H1`: Purely repeated odd-prime support (`S = n.primeFactors.erase 2`), equipped with
  `S.card ≤ padicValNat 2 n + 1`.
- `H2`: Mixed support (`∃ q ∈ n.primeFactors.erase 2, q ∉ S`, so `n.factorization q = 1`),
  equipped with `(n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1

open Finset
open scoped BigOperators

private theorem odd_prime_card_budget {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h2 : ∀ m : ℕ, 0 < m → ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p) = 2 * m →
      (m.primeFactors.erase 2).card ≤ m.factorization 2 + 1) :
    S ⊆ n.primeFactors.erase 2 ∧ (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
  have hsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hp_prime, hp2, hpsq⟩ := (hS p).mp hp
    have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpsq
    exact mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp_prime, hpn, hn.2.ne'⟩⟩
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have hbud := h2 n hn.2 hprod
  rw [Nat.factorization_def n Nat.prime_two] at hbud
  exact ⟨hsub, hbud⟩

/-- Purely repeated odd-prime support (`S = n.primeFactors.erase 2`) with `S.card ≤ padicValNat 2 n + 1`. -/
def H1 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S = n.primeFactors.erase 2 →
    S.card ≤ padicValNat 2 n + 1 →
    S.card ≤ K

/-- Mixed odd-prime support with an explicit simple odd prime `q ∈ n.primeFactors.erase 2 \ S`. -/
def H2 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S ⊆ n.primeFactors.erase 2 →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    (∃ q ∈ n.primeFactors.erase 2, q ∉ S) →
    S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3.H3 := by
  intro h1 h2 hc1 hc2
  obtain ⟨K₁, hK₁⟩ := h1 hc1 hc2
  obtain ⟨K₂, hK₂⟩ := h2 hc1 hc2
  refine ⟨max K₁ K₂, ?_⟩
  intro n hn hnsq S hS hbad
  obtain ⟨hsub, hbud⟩ := odd_prime_card_budget hn hS hc2
  by_cases hfull : S = n.primeFactors.erase 2
  · exact (hK₁ n hn hnsq S hS hbad hfull ((card_le_card hsub).trans hbud)).trans
      (le_max_left _ _)
  · have hex : ∃ q ∈ n.primeFactors.erase 2, q ∉ S := by
      by_contra! hall
      exact hfull (Subset.antisymm hsub hall)
    exact (hK₂ n hn hnsq S hS hbad hsub hbud hex).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1