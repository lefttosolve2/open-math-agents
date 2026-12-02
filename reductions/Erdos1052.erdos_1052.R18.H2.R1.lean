import OMAReductions.R_Erdos1052_erdos_1052_R18
import Mathlib

-- Reduction Erdos1052.erdos_1052.R18.H2.R1 of step Erdos1052.erdos_1052.R18.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos1052_erdos_1052_R18.H2` into the three `3`-adic valuation regimes matching the
ternary donor structure `D₃(n)`:
- `H1`: `3`-free regime `v_3(n) = 0` (where `D₃(n) = ∅` and all `2 (mod 3)` prime factors have even
  multiplicity).
- `H2`: simple-ternary regime `v_3(n) = 1` (where `D₃(n) = {p₀}` is a singleton donor with
  `v_3(1 + p₀ ^ v_{p₀}(n)) = 1`).
- `H3`: higher `3`-adic valuation regime `2 ≤ v_3(n)` (where `9 ∣ n`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R18_H2_R1

open Finset
open scoped BigOperators

/-- `3`-free regime (`v_3(n) = 0`): uniform `2`-adic exponent bound when `n.factorization 3 = 0`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ p e : ℕ, p.«Prime» → p ≠ 3 → 1 ≤ e → (3 ∣ 1 + p ^ e ↔ p % 3 = 2 ∧ Odd e)) →
    (let D₃ := (n.primeFactors.erase 3).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
     n.factorization 3 = ∑ p ∈ D₃, (1 + p ^ n.factorization p).factorization 3 ∧
     D₃.card ≤ n.factorization 3 ∧
     (¬ 3 ∣ n ↔ D₃ = ∅) ∧
     (n.factorization 3 = 1 ↔
       ∃ p₀ : ℕ, D₃ = {p₀} ∧ (1 + p₀ ^ n.factorization p₀).factorization 3 = 1)) →
    n.factorization 3 = 0 →
    padicValNat 2 n ≤ A

/-- Simple-ternary regime (`v_3(n) = 1`): uniform `2`-adic exponent bound when
`n.factorization 3 = 1`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ p e : ℕ, p.«Prime» → p ≠ 3 → 1 ≤ e → (3 ∣ 1 + p ^ e ↔ p % 3 = 2 ∧ Odd e)) →
    (let D₃ := (n.primeFactors.erase 3).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
     n.factorization 3 = ∑ p ∈ D₃, (1 + p ^ n.factorization p).factorization 3 ∧
     D₃.card ≤ n.factorization 3 ∧
     (¬ 3 ∣ n ↔ D₃ = ∅) ∧
     (n.factorization 3 = 1 ↔
       ∃ p₀ : ℕ, D₃ = {p₀} ∧ (1 + p₀ ^ n.factorization p₀).factorization 3 = 1)) →
    n.factorization 3 = 1 →
    padicValNat 2 n ≤ A

/-- Higher `3`-adic valuation regime (`2 ≤ v_3(n)`): uniform `2`-adic exponent bound when
`2 ≤ n.factorization 3`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ p e : ℕ, p.«Prime» → p ≠ 3 → 1 ≤ e → (3 ∣ 1 + p ^ e ↔ p % 3 = 2 ∧ Odd e)) →
    (let D₃ := (n.primeFactors.erase 3).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
     n.factorization 3 = ∑ p ∈ D₃, (1 + p ^ n.factorization p).factorization 3 ∧
     D₃.card ≤ n.factorization 3 ∧
     (¬ 3 ∣ n ↔ D₃ = ∅) ∧
     (n.factorization 3 = 1 ↔
       ∃ p₀ : ℕ, D₃ = {p₀} ∧ (1 + p₀ ^ n.factorization p₀).factorization 3 = 1)) →
    2 ≤ n.factorization 3 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R18.H2 := by
  intro h0 h1 h2
  dsimp only [H1, H2, H3, OMA.R_Erdos1052_erdos_1052_R18.H2] at h0 h1 h2 ⊢
  obtain ⟨A0, hA0⟩ := h0
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A0 (max A1 A2), ?_⟩
  intro n hn ha4 hbal h2bal hmod3 h3spec
  by_cases hv0 : n.factorization 3 = 0
  · exact (hA0 n hn ha4 hbal h2bal hmod3 h3spec hv0).trans (le_max_left A0 (max A1 A2))
  · by_cases hv1 : n.factorization 3 = 1
    · exact (hA1 n hn ha4 hbal h2bal hmod3 h3spec hv1).trans
        ((le_max_left A1 A2).trans (le_max_right A0 (max A1 A2)))
    · have hv2 : 2 ≤ n.factorization 3 := by omega
      exact (hA2 n hn ha4 hbal h2bal hmod3 h3spec hv2).trans
        ((le_max_right A1 A2).trans (le_max_right A0 (max A1 A2)))

end OMA.R_Erdos1052_erdos_1052_R18_H2_R1
