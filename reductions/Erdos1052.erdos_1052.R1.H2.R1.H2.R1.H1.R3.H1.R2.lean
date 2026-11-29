import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3

/-!
# Euler Balance, Odd-Prime Support Cap, and Exact Mod-4 2-Adic Shift Valuation (`R2`)

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1` by isolating three structural invariants of unitary perfect numbers `n`:
1. `H1`: Unitary Euler balance `0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
2. `H2`: Odd-prime support cap `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`.
3. `H3`: Exact 2-adic shift valuation `(1 + p ^ e).factorization 2 = 1` when `Even e ∨ p % 4 = 1`.
4. `H4`: Target `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1` equipped with all three invariants instantiated on `n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H1_R2

open scoped Classical

/-- Unitary-perfect Euler product balance identity for `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Odd-prime support cardinality cap from 2-adic valuation conservation. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- Exact 2-adic valuation `v_2(1 + p^e) = 1` whenever `Even e ∨ p % 4 = 1`. -/
def H3 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1

/-- Target `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1` equipped with Euler balance, odd-prime support cap, and mod-4 2-adic shift law. -/
def H4 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → (Even (n.factorization p) ∨ p % 4 = 1) →
      (1 + p ^ n.factorization p).factorization 2 = 1) → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    S.card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨A, fun n hn => ?_⟩
  obtain ⟨hpos, hbal⟩ := h1 n hn
  exact hA n hn hpos hbal (h2 n hpos hbal)
    (fun p hp hp2 hc => h3 p (n.factorization p) (Nat.prime_of_mem_primeFactors hp) hp2 hc)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H1_R2
