import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1
import Mathlib

/-! Split at the least admissible odd n. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H1_R1

open SimpleGraph AlspachConjecture

def H1 : Prop := ∀ (n : ℕ), Odd n → n ≤ 14 → n = 3 → ∀ m : Multiset ℕ,
        (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 →
        ∃ C : Multiset (Cycle (completeGraph (Fin n))),
          IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m
def H2 : Prop := ∀ (n : ℕ), Odd n → n ≤ 14 → n ≠ 3 → ∀ m : Multiset ℕ,
        (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 →
        ∃ C : Multiset (Cycle (completeGraph (Fin n))),
          IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m
theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_R1.H1 := by
  intro hA hB n hodd h14
  by_cases h : n = 3
  · exact hA n hodd h14 h
  · exact hB n hodd h14 h
end OMA.R_AlspachConjecture_alspach_conjecture_R1_H1_R1
