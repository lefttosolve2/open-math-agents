import OMAReductions.R_Erdos1052_erdos_1052_R20
import Mathlib

-- Reduction Erdos1052.erdos_1052.R20.H2.R1 of step Erdos1052.erdos_1052.R20.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos1052_erdos_1052_R20.H2` into the three `5`-adic valuation regimes matching the
pentadic donor structure `D₅(n)`:
- `H1`: `5`-free regime `v_5(n) = 0` (where `D₅(n) = ∅` and `padicValNat 2 n % 4 ≠ 2`).
- `H2`: simple-pentadic regime `v_5(n) = 1` (where `D₅(n) = {p₀}` is a singleton donor with
  `v_5(1 + p₀ ^ v_{p₀}(n)) = 1`).
- `H3`: higher `5`-adic valuation regime `2 ≤ v_5(n)` (where `25 ∣ n`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R20_H2_R1

open Finset
open scoped BigOperators

/-- `5`-free regime (`v_5(n) = 0`): uniform `2`-adic exponent bound when `n.factorization 5 = 0`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (let D₅ := (n.primeFactors.erase 5).filter (fun p =>
      (p % 5 = 4 ∧ n.factorization p % 2 = 1) ∨
      ((p % 5 = 2 ∨ p % 5 = 3) ∧ n.factorization p % 4 = 2))
     n.factorization 5 = ∑ p ∈ D₅, (1 + p ^ n.factorization p).factorization 5 ∧
     D₅.card ≤ n.factorization 5 ∧
     (¬ 5 ∣ n ↔ D₅ = ∅) ∧
     (padicValNat 2 n % 4 = 2 → 5 ∣ n) ∧
     (n.factorization 5 = 1 ↔
       ∃ p₀ : ℕ, D₅ = {p₀} ∧ (1 + p₀ ^ n.factorization p₀).factorization 5 = 1)) →
    n.factorization 5 = 0 →
    padicValNat 2 n ≤ A

/-- Simple-pentadic regime (`v_5(n) = 1`): uniform `2`-adic exponent bound when
`n.factorization 5 = 1`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (let D₅ := (n.primeFactors.erase 5).filter (fun p =>
      (p % 5 = 4 ∧ n.factorization p % 2 = 1) ∨
      ((p % 5 = 2 ∨ p % 5 = 3) ∧ n.factorization p % 4 = 2))
     n.factorization 5 = ∑ p ∈ D₅, (1 + p ^ n.factorization p).factorization 5 ∧
     D₅.card ≤ n.factorization 5 ∧
     (¬ 5 ∣ n ↔ D₅ = ∅) ∧
     (padicValNat 2 n % 4 = 2 → 5 ∣ n) ∧
     (n.factorization 5 = 1 ↔
       ∃ p₀ : ℕ, D₅ = {p₀} ∧ (1 + p₀ ^ n.factorization p₀).factorization 5 = 1)) →
    n.factorization 5 = 1 →
    padicValNat 2 n ≤ A

/-- Higher `5`-adic valuation regime (`2 ≤ v_5(n)`): uniform `2`-adic exponent bound when
`2 ≤ n.factorization 5`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (let D₅ := (n.primeFactors.erase 5).filter (fun p =>
      (p % 5 = 4 ∧ n.factorization p % 2 = 1) ∨
      ((p % 5 = 2 ∨ p % 5 = 3) ∧ n.factorization p % 4 = 2))
     n.factorization 5 = ∑ p ∈ D₅, (1 + p ^ n.factorization p).factorization 5 ∧
     D₅.card ≤ n.factorization 5 ∧
     (¬ 5 ∣ n ↔ D₅ = ∅) ∧
     (padicValNat 2 n % 4 = 2 → 5 ∣ n) ∧
     (n.factorization 5 = 1 ↔
       ∃ p₀ : ℕ, D₅ = {p₀} ∧ (1 + p₀ ^ n.factorization p₀).factorization 5 = 1)) →
    2 ≤ n.factorization 5 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R20.H2 := by
  intro h0 h1 h2
  dsimp only [H1, H2, H3, OMA.R_Erdos1052_erdos_1052_R20.H2] at h0 h1 h2 ⊢
  obtain ⟨A0, hA0⟩ := h0
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A0 (max A1 A2), ?_⟩
  intro n hn ha4 hbal h2bal h5spec
  by_cases hv0 : n.factorization 5 = 0
  · exact (hA0 n hn ha4 hbal h2bal h5spec hv0).trans (le_max_left A0 (max A1 A2))
  · by_cases hv1 : n.factorization 5 = 1
    · exact (hA1 n hn ha4 hbal h2bal h5spec hv1).trans
        ((le_max_left A1 A2).trans (le_max_right A0 (max A1 A2)))
    · have hv2 : 2 ≤ n.factorization 5 := by omega
      exact (hA2 n hn ha4 hbal h2bal h5spec hv2).trans
        ((le_max_right A1 A2).trans (le_max_right A0 (max A1 A2)))

end OMA.R_Erdos1052_erdos_1052_R20_H2_R1
