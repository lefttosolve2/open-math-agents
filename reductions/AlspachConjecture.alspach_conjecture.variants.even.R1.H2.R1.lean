import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R1
import Mathlib

/-! Split at the least admissible even n. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R1_H2_R1

open SimpleGraph AlspachConjecture
open Classical

def H1 : Prop := ∀ (n : ℕ), Even n → 4 ≤ n → n = 4 → ∀ (I : (completeGraph (Fin n)).Subgraph), I.IsPerfectMatching → ∀ (m : Multiset ℕ), (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → (∃ x ∈ m, Odd x) → m.sum = n.choose 2 - n / 2 → ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)), IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = m
def H2 : Prop := ∀ (n : ℕ), Even n → 4 ≤ n → n ≠ 4 → ∀ (I : (completeGraph (Fin n)).Subgraph), I.IsPerfectMatching → ∀ (m : Multiset ℕ), (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → (∃ x ∈ m, Odd x) → m.sum = n.choose 2 - n / 2 → ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)), IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = m
theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R1.H2 := by
  intro hA hB n hev h4
  by_cases h : n = 4
  · exact hA n hev h4 h
  · exact hB n hev h4 h
end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R1_H2_R1
