import OMAReductions.R_ABC_abc_R2_H2_R1
import Mathlib

/-! Split at the least admissible u. -/

namespace OMA.R_ABC_abc_R2_H2_R1_H1_R1

def H1 : Prop := ∀ u v : ℕ, 0 < u → u < v → u.Coprime v → u = 1 →
        ABC.radical (u ^ 4 * (v ^ 4 - u ^ 4) * v ^ 4) =
          ABC.radical u * ABC.radical (v ^ 4 - u ^ 4) * ABC.radical v
def H2 : Prop := ∀ u v : ℕ, 0 < u → u < v → u.Coprime v → u ≠ 1 →
        ABC.radical (u ^ 4 * (v ^ 4 - u ^ 4) * v ^ 4) =
          ABC.radical u * ABC.radical (v ^ 4 - u ^ 4) * ABC.radical v
theorem main : H1 → H2 → OMA.R_ABC_abc_R2_H2_R1.H1 := by
  intro hA hB u v hu huv hc
  by_cases h : u = 1
  · exact hA u v hu huv hc h
  · exact hB u v hu huv hc h
end OMA.R_ABC_abc_R2_H2_R1_H1_R1
