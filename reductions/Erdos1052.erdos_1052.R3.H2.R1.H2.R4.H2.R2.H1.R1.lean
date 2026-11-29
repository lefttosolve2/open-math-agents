import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R2.H1.R1
-- Credit: @Lexovian

/-!
# Subbarao-Warren Exact 2-Adic Conservation and Coprime Unitary Divisibility Reduction

Splits uniform boundedness of odd prime factors of unitary perfect numbers (`4 ≤ ω(n)`) into:
1. `H1`: Exact Subbarao-Warren structural invariants for every unitary perfect `n` with `4 ≤ ω(n)`:
   - `2 ≤ n.factorization 2` (`4 ∣ n`),
   - exact 2-adic valuation conservation `n.factorization 2 + 1 = ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2`,
   - Fermat-type divisibility `(1 + 2 ^ n.factorization 2) ∣ n / 2 ^ n.factorization 2`, and
   - odd prime-power unitary divisibility `(1 + q ^ n.factorization q) ∣ (2 * n) / q ^ n.factorization q`.
2. `H2`: Uniform upper bound restricted to prime factors `5 ≤ p` under the full Subbarao-Warren invariant system
   (`p = 3` is discharged unconditionally in `main` via `max P 3`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    2 ≤ n.factorization 2 ∧
    n.factorization 2 + 1 =
      ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2 ∧
    (1 + 2 ^ n.factorization 2) ∣ (n / 2 ^ n.factorization 2) ∧
    ∀ q ∈ n.primeFactors.erase 2,
      (1 + q ^ n.factorization q) ∣ (2 * n) / q ^ n.factorization q

def H2 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    2 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2 →
    (1 + 2 ^ n.factorization 2) ∣ (n / 2 ^ n.factorization 2) →
    (∀ q ∈ n.primeFactors.erase 2,
      (1 + q ^ n.factorization q) ∣ (2 * n) / q ^ n.factorization q) →
    ∀ p ∈ n.primeFactors, 5 ≤ p → p ≤ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2.H1 := by
  intro h1 h2
  obtain ⟨P, hP⟩ := h2
  refine ⟨max P 3, ?_⟩
  intro n hn hcard p hp hp2
  by_cases hp5 : 5 ≤ p
  · obtain ⟨ha, hsum, hd2, hdq⟩ := h1 n hn hcard
    exact le_trans (hP n hn hcard ha hsum hd2 hdq p hp hp5) (le_max_left P 3)
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := hp_odd
    have hp3 : p ≤ 3 := by omega
    exact le_trans hp3 (le_max_right P 3)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H1_R1
