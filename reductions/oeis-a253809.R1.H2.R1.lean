import OMAReductions.R_oeis_a253809_R1
import Mathlib

/-! Split at the least z above 25. -/

namespace OMA.R_oeis_a253809_R1_H2_R1

open OMA.S_oeis_a253809

def H1 : Prop := ∀ x y x' y' z : ℕ, 25 < z → IsOrderedMarkoff x y z → IsOrderedMarkoff x' y' z → z = 26 → x = x' ∧ y = y'
def H2 : Prop := ∀ x y x' y' z : ℕ, 25 < z → IsOrderedMarkoff x y z → IsOrderedMarkoff x' y' z → z ≠ 26 → x = x' ∧ y = y'
theorem main : H1 → H2 → OMA.R_oeis_a253809_R1.H2 := by
  intro hA hB x y x' y' z h25 hm1 hm2
  by_cases h : z = 26
  · exact hA x y x' y' z h25 hm1 hm2 h
  · exact hB x y x' y' z h25 hm1 hm2 h
end OMA.R_oeis_a253809_R1_H2_R1
