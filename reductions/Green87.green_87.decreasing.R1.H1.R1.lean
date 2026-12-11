import OMAReductions.R_Green87_green_87_decreasing_R1
import Mathlib
namespace OMA.R_Green87_green_87_decreasing_R1_H1_R1
open Filter Topology
def H1 : Prop := ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ Green87.i n k) atTop (𝓝 (p k))) → p 2 < p 1
def H2 : Prop := ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ Green87.i n k) atTop (𝓝 (p k))) → p 1 < p 0
theorem main : H1 → H2 → OMA.R_Green87_green_87_decreasing_R1.H1 := by
  intro h1 h2 p hp
  exact ⟨h1 p hp, h2 p hp⟩
end OMA.R_Green87_green_87_decreasing_R1_H1_R1
