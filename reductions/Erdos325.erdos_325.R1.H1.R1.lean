import OMAReductions.R_Erdos325_erdos_325_R1
import Mathlib

/-! Split at the least admissible k. -/

namespace OMA.R_Erdos325_erdos_325_R1_H1_R1

open Asymptotics Filter Finset

def H1 : Prop := ∀ k : ℕ, 3 ≤ k → k < 26 → k = 3 →
        (fun x : ℕ => (x : ℝ) ^ (3 / k : ℝ)) =O[atTop]
          (fun x : ℕ => (Erdos325.cardIsSumThreePowerBelow k x : ℝ))
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → k < 26 → k ≠ 3 →
        (fun x : ℕ => (x : ℝ) ^ (3 / k : ℝ)) =O[atTop]
          (fun x : ℕ => (Erdos325.cardIsSumThreePowerBelow k x : ℝ))
theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_R1.H1 := by
  intro hA hB k h3 h26
  by_cases h : k = 3
  · exact hA k h3 h26 h
  · exact hB k h3 h26 h
end OMA.R_Erdos325_erdos_325_R1_H1_R1
