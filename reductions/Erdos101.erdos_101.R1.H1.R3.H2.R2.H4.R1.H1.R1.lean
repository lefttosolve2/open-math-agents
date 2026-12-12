import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1

open EuclideanGeometry
open scoped Classical

/-- Strict sign patterns index the chambers of the central arrangement with
normals (p₀,p₁,1). Adding a great circle cuts it into arcs at the old
intersection points and adds one chamber per arc. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    let chambers := { U : Finset ℝ² | ∃ a b c : ℝ,
      (∀ p ∈ T, a * p 0 + b * p 1 + c ≠ 0) ∧
      U = T.filter (fun p => 0 < a * p 0 + b * p 1 + c) }
    let t := fun k => (linesWithPointsFor k (T : Set ℝ²)).ncard
    chambers.ncard = 2 + 2 * (t 2 + 2 * t 3 + 3 * t 4)

/-- Each spherical chamber has at least three sides. A k-point line gives
two antipodal vertices of degree 2k, so contributes 4k side incidences
to the total, counting both sides of every edge. -/
def H2 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    let chambers := { U : Finset ℝ² | ∃ a b c : ℝ,
      (∀ p ∈ T, a * p 0 + b * p 1 + c ≠ 0) ∧
      U = T.filter (fun p => 0 < a * p 0 + b * p 1 + c) }
    let t := fun k => (linesWithPointsFor k (T : Set ℝ²)).ncard
    3 * chambers.ncard ≤ 4 * (2 * t 2 + 3 * t 3 + 4 * t 4)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1.H1 := by
  intro count sides T hT h5
  have hc := count T hT h5
  have hs := sides T hT h5
  dsimp only at hc hs
  rw [hc] at hs
  omega

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1
