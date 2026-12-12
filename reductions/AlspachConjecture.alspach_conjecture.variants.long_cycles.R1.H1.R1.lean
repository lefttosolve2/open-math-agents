import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R1
import Mathlib

/-! Split at the least admissible odd n. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R1_H1_R1

open SimpleGraph AlspachConjecture

def H1 : Prop := ∀ (n : ℕ), Odd n → 5 ≤ n → n = 5 → ∀ m : Multiset ℕ,
        (∀ x ∈ m, x = n) → m.sum = n.choose 2 →
          ∃ C : Multiset (Cycle (completeGraph (Fin n))),
            IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m
def H2 : Prop := ∀ (n : ℕ), Odd n → 5 ≤ n → n ≠ 5 → ∀ m : Multiset ℕ,
        (∀ x ∈ m, x = n) → m.sum = n.choose 2 →
          ∃ C : Multiset (Cycle (completeGraph (Fin n))),
            IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m
theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R1.H1 := by
  intro hA hB n hodd h5
  by_cases h : n = 5
  · exact hA n hodd h5 h
  · exact hB n hodd h5 h
end OMA.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R1_H1_R1
