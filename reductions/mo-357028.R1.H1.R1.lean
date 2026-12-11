import OMAReductions.R_mo_357028_R1
import Mathlib
namespace OMA.R_mo_357028_R1_H1_R1
open MeasureTheory
open OMA.S_mo_357028
def H1 : Prop :=
  (1 / (2 * Real.pi ^ 2)) ∈ {C : ℝ | ∀ u : ℝ × ℝ → ℝ, Admissible u → sqNorm u ≤ C * energy u}
def H2 : Prop :=
  ∀ a ∈ {C : ℝ | ∀ u : ℝ × ℝ → ℝ, Admissible u → sqNorm u ≤ C * energy u},
    (1 / (2 * Real.pi ^ 2)) ≤ a
theorem main : H1 → H2 → OMA.R_mo_357028_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_mo_357028_R1_H1_R1
