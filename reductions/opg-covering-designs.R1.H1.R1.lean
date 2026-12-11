import OMAReductions.R_opg_covering_designs_R1
import Mathlib
namespace OMA.R_opg_covering_designs_R1_H1_R1
open OMA.S_opg_covering_designs
open Filter
open scoped Topology
def H1 : Prop := ∀ k t : ℕ, 1 ≤ t → t ≤ k → t = 1 → Tendsto (fun v : ℕ => coveringDensity v k t) atTop (𝓝 1)
def H2 : Prop := ∀ k t : ℕ, 1 ≤ t → t ≤ k → t ≠ 1 → Tendsto (fun v : ℕ => coveringDensity v k t) atTop (𝓝 1)
theorem main : H1 → H2 → OMA.R_opg_covering_designs_R1.H1 := by
  intro h1 h2 k t ht1 htk
  by_cases h : t = 1
  · exact h1 k t ht1 htk h
  · exact h2 k t ht1 htk h
end OMA.R_opg_covering_designs_R1_H1_R1
