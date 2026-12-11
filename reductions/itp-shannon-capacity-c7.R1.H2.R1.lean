import OMAReductions.R_itp_shannon_capacity_c7_R1
import Mathlib
namespace OMA.R_itp_shannon_capacity_c7_R1_H2_R1

open OMA.S_itp_shannon_capacity_c7
open SimpleGraph

def H1 : Prop := ∀ k : ℕ, 3 ≤ k → k = 3 → shannonCapacity (cycleGraph (2 * k + 1)) ≠ lovaszThetaOddCycle (2 * k + 1)
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → k ≠ 3 → shannonCapacity (cycleGraph (2 * k + 1)) ≠ lovaszThetaOddCycle (2 * k + 1)
theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R1.H2 := by
  intro h1 h2 k hk
  by_cases h : k = 3
  · exact h1 k hk h
  · exact h2 k hk h
end OMA.R_itp_shannon_capacity_c7_R1_H2_R1
