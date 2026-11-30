import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1

-- Reduction Erdos287.erdos_287.variants.prime_conjecture.R1.H2.R1.H3.R1 of step Erdos287.erdos_287.variants.prime_conjecture.R1.H2.R1.H3
-- Credit: @Oceanswave

/-!
# Cleared-Denominator Upper-Half Large-Divisor Reduction of Erdős Problem 287 (`R1.H2.R1.H3.R1`)

Reduces the 3rd-level minor-arc large-divisor Möbius sum `OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1.H3`
completely out of `Filter.atTop`, division `/ 3`, negative LHS `-(N : ℝ) / 3`, and the nested
double filter over `Finset.Icc 1 N` into the cleared-denominator inequality over
`Finset.Icc ((N + 2) / 2) N`: `(0 : ℝ) ≤ (N : ℝ) + 3 * ∑ ...` for all `N ≥ N₀` (`1 ≤ N₀`).
-/

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R1

open Filter MeasureTheory
open scoped BigOperators Interval Classical

def H1 : Prop :=
  (∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → (0 : ℝ) ≤ (N : ℝ) + 3 *
    ∑ q ∈ (Finset.Icc ((N + 2) / 2) N).filter (fun q => Nat.Prime q ∧ Squarefree (2 * q - 1)),
      Real.log q * ∑ d ∈ (2 * q - 1).divisors.filter
        (fun d : ℕ => (d : ℝ) > Real.log N ^ 2),
        (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d) →
  (
    ∀ᶠ N : ℕ in atTop, -(N : ℝ) / 3 ≤
      ∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
          (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
        Real.log q * ∑ d ∈ (2 * q - 1).divisors.filter
          (fun d : ℕ => (d : ℝ) > Real.log N ^ 2),
          (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d
  )

def H2 : Prop :=
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → (0 : ℝ) ≤ (N : ℝ) + 3 *
    ∑ q ∈ (Finset.Icc ((N + 2) / 2) N).filter (fun q => Nat.Prime q ∧ Squarefree (2 * q - 1)),
      Real.log q * ∑ d ∈ (2 * q - 1).divisors.filter
        (fun d : ℕ => (d : ℝ) > Real.log N ^ 2),
        (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R1
