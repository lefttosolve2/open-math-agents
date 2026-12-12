import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R1
import Mathlib

/-! Split at the least admissible odd n. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R1_H1_R1

open SimpleGraph AlspachConjecture

def H1 : Prop := ∀ (n : ℕ), Odd n → 3 ≤ n → n = 3 →
        ∃ D : Fin ((n - 1) / 2) → SimpleGraph (Fin n),
          (∀ i, Nonempty (D i ≃g cycleGraph n)) ∧
          ∀ u v, (completeGraph (Fin n)).Adj u v ↔ ∃! i, (D i).Adj u v
def H2 : Prop := ∀ (n : ℕ), Odd n → 3 ≤ n → n ≠ 3 →
        ∃ D : Fin ((n - 1) / 2) → SimpleGraph (Fin n),
          (∀ i, Nonempty (D i ≃g cycleGraph n)) ∧
          ∀ u v, (completeGraph (Fin n)).Adj u v ↔ ∃! i, (D i).Adj u v
theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R1.H1 := by
  intro hA hB n hodd h3
  by_cases h : n = 3
  · exact hA n hodd h3 h
  · exact hB n hodd h3 h
end OMA.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R1_H1_R1
