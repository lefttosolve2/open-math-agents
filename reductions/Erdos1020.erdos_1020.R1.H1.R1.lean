import OMAReductions.R_Erdos1020_erdos_1020_R1
import Mathlib

/-! Split at the least admissible r. -/

namespace OMA.R_Erdos1020_erdos_1020_R1_H1_R1

open Finset Erdos1020

def H1 : Prop := ∀ r : ℕ, 3 ≤ r → r = 3 → ∀ n k : ℕ, 0 < k → r * k - 1 ≤ n →
        max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k
def H2 : Prop := ∀ r : ℕ, 3 ≤ r → r ≠ 3 → ∀ n k : ℕ, 0 < k → r * k - 1 ≤ n →
        max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k
theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1.H1 := by
  intro hA hB r hr
  by_cases h : r = 3
  · exact hA r hr h
  · exact hB r hr h
end OMA.R_Erdos1020_erdos_1020_R1_H1_R1
