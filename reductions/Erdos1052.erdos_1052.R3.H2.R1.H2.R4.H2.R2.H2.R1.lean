import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R2.H2.R1
-- Credit: @Lexovian

/-!
# Powerful-Exponent Restriction, Base-3 Logarithmic Ceiling, and Even-Exponent 2-Adic Valuation

Splits uniform boundedness of odd prime exponents `v_p(n)` of unitary perfect numbers (`4 ≤ ω(n)`) into:
1. `H1`: Concrete odd prime-power properties for every unitary perfect `n` and odd `p ∈ n.primeFactors`:
   - `3 ≤ p`,
   - odd-part prime-power bound `p ^ n.factorization p ≤ n / 2 ^ n.factorization 2`,
   - logarithmic exponent ceiling `n.factorization p ≤ Nat.log 3 (n / 2 ^ n.factorization 2)`, and
   - exact 2-adic valuation `(1 + p ^ n.factorization p).factorization 2 = 1` whenever `Even (n.factorization p)`
     (since an odd square is `1 mod 4`, making `1 + p ^ e ≡ 2 mod 4`).
2. `H2`: Uniform exponent bound restricted to powerful odd prime factors (`2 ≤ n.factorization p`),
   discharging all linear odd prime factors (`n.factorization p ≤ 1`) unconditionally in `main` via `max E 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p ≠ 2 →
      3 ≤ p ∧
      p ^ n.factorization p ≤ n / 2 ^ n.factorization 2 ∧
      n.factorization p ≤ Nat.log 3 (n / 2 ^ n.factorization 2) ∧
      (Even (n.factorization p) → (1 + p ^ n.factorization p).factorization 2 = 1)

def H2 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors, p ≠ 2 → 2 ≤ n.factorization p →
      3 ≤ p →
      p ^ n.factorization p ≤ n / 2 ^ n.factorization 2 →
      n.factorization p ≤ Nat.log 3 (n / 2 ^ n.factorization 2) →
      (Even (n.factorization p) → (1 + p ^ n.factorization p).factorization 2 = 1) →
      n.factorization p ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2.H2 := by
  intro h1 h2
  obtain ⟨E, hE⟩ := h2
  refine ⟨max E 1, ?_⟩
  intro n hn hcard p hp hp2
  by_cases he2 : 2 ≤ n.factorization p
  · obtain ⟨hp3, hpow, hlog, heven⟩ := h1 n hn p hp hp2
    exact le_trans (hE n hn hcard p hp hp2 he2 hp3 hpow hlog heven) (le_max_left E 1)
  · have he1 : n.factorization p ≤ 1 := by omega
    exact le_trans he1 (le_max_right E 1)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R1
