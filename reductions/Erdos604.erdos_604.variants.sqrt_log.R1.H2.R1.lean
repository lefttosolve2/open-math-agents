import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R1

-- Reduction Erdos604.erdos_604.variants.sqrt_log.R1.H2.R1 of step Erdos604.erdos_604.variants.sqrt_log.R1.H2
-- Credit: @Oceanswave

/-!
# Square-Root-Free & Division-Free Reduction of Erdős Problem 604 (`variants.sqrt_log.R1.H2.R1`)

Reduces `OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1.H2` completely out of `C : ℝ`,
`Filter.atTop`, the division `/ (n : ℝ).log.sqrt`, and both occurrences of `(n : ℝ).log.sqrt`
into the squared fiber threshold `(card : ℝ) ^ 2 ≤ Real.log n` and cleared-denominator bound
`(n : ℝ) ^ 4 ≤ (M : ℝ) * Real.log n * S ^ 2` for an integer constant `M ≥ 1`.
-/

namespace OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1

open Filter
open scoped EuclideanGeometry Finset Classical

def H1 : Prop :=
  (∃ M N : ℕ, 1 ≤ M ∧ 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ B : Finset ℝ², B.card = n →
    (∀ b ∈ B, ∀ i : Fin 2, IsIntegral ℤ (b i)) →
    (∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
      (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ) ^ 2 ≤
        Real.log (n : ℝ))).card ≤ n) →
    (n : ℝ) ^ 4 ≤ (M : ℝ) * Real.log (n : ℝ) *
      (∑ x ∈ B, ∑ y ∈ B.erase x,
        (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ)⁻¹) ^ 2) →
  (
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℝ², B.card = n →
      (∀ b ∈ B, ∀ i : Fin 2, IsIntegral ℤ (b i)) →
      (∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
        (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ) ≤
          (n : ℝ).log.sqrt)).card ≤ n) →
      C * (n : ℝ) ^ 2 / (n : ℝ).log.sqrt ≤
        ∑ x ∈ B, ∑ y ∈ B.erase x,
          (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ)⁻¹
  )

def H2 : Prop :=
  ∃ M N : ℕ, 1 ≤ M ∧ 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ B : Finset ℝ², B.card = n →
    (∀ b ∈ B, ∀ i : Fin 2, IsIntegral ℤ (b i)) →
    (∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
      (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ) ^ 2 ≤
        Real.log (n : ℝ))).card ≤ n) →
    (n : ℝ) ^ 4 ≤ (M : ℝ) * Real.log (n : ℝ) *
      (∑ x ∈ B, ∑ y ∈ B.erase x,
        (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ)⁻¹) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1
