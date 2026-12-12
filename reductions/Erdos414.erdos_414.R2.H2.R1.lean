import OMAReductions.R_Erdos414_erdos_414_R2
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_Erdos414_erdos_414_R2_H2_R1

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n = 2 → ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ ∃ i j : ℕ,
        (fun x : ℕ => x + ∏ p ∈ x.primeFactors, (x.factorization p + 1))^[i] n =
        (fun x : ℕ => x + ∏ p ∈ x.primeFactors, (x.factorization p + 1))^[j] m
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≠ 2 → ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ ∃ i j : ℕ,
        (fun x : ℕ => x + ∏ p ∈ x.primeFactors, (x.factorization p + 1))^[i] n =
        (fun x : ℕ => x + ∏ p ∈ x.primeFactors, (x.factorization p + 1))^[j] m
theorem main : H1 → H2 → OMA.R_Erdos414_erdos_414_R2.H2 := by
  intro hA hB n hn
  by_cases h : n = 2
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_Erdos414_erdos_414_R2_H2_R1
