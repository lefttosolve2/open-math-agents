import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 8 < n →
        n % 162 ∉ ({0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
        n = 9 → 2 ∈ Nat.digits 3 (2 ^ n)
def H2 : Prop := ∀ n : ℕ, 8 < n →
        n % 162 ∉ ({0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
        n ≠ 9 → 2 ∈ Nat.digits 3 (2 ^ n)
theorem main : H1 → H2 → OMA.R_Arxiv_2107_12475_CollatzLike_R1.H1 := by
  intro hA hB n h8 hne
  by_cases h : n = 9
  · exact hA n h8 hne h
  · exact hB n h8 hne h
end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H1_R1
