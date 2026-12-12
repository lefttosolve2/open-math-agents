import OMAReductions.R_Erdos1178_erdos_1178_R2
import Mathlib
namespace OMA.R_Erdos1178_erdos_1178_R2_H1_R1
def H1 : Prop := ∀ r : ℕ, 3 ≤ r → r = 3 → Hypergraph.sparseConfigurationThreshold r 3 = (((r - 2) * 3 + 3 : ℕ) : ℕ∞)
def H2 : Prop := ∀ r : ℕ, 3 ≤ r → r ≠ 3 → Hypergraph.sparseConfigurationThreshold r 3 = (((r - 2) * 3 + 3 : ℕ) : ℕ∞)
theorem main : H1 → H2 → OMA.R_Erdos1178_erdos_1178_R2.H1 := by
  intro h1 h2 r hr
  by_cases h : r = 3
  · exact h1 r hr h
  · exact h2 r hr h
end OMA.R_Erdos1178_erdos_1178_R2_H1_R1
