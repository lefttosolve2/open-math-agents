import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/-- A full-dimensional pointed chamber has at least three facets. Crossing a
facet changes the sign of exactly its defining point. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    let C := T.powerset.filter (fun U => ∃ a b c : ℝ,
      (∀ p ∈ T, a * p 0 + b * p 1 + c ≠ 0) ∧
      U = T.filter (fun p => 0 < a * p 0 + b * p 1 + c))
    let side := fun (U : Finset ℝ²) (p : ℝ²) =>
      (if p ∈ U then U.erase p else insert p U) ∈ C
    ∀ U ∈ C, 3 ≤ (T.filter (side U)).card

/-- On the great circle for p, every distinct determined line through p gives
two cut points. Each intervening arc borders two chambers. -/
def H2 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    let C := T.powerset.filter (fun U => ∃ a b c : ℝ,
      (∀ p ∈ T, a * p 0 + b * p 1 + c ≠ 0) ∧
      U = T.filter (fun p => 0 < a * p 0 + b * p 1 + c))
    let side := fun (U : Finset ℝ²) (p : ℝ²) =>
      (if p ∈ U then U.erase p else insert p U) ∈ C
    let d := fun p : ℝ² => ((T.erase p).image (fun q => affineSpan ℝ {p, q})).card
    ∀ p ∈ T, (C.filter (fun U => side U p)).card ≤ 4 * d p

/-- Count incident point-line pairs by the multiplicity of the line. -/
def H3 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    let d := fun p : ℝ² => ((T.erase p).image (fun q => affineSpan ℝ {p, q})).card
    let t := fun k => (linesWithPointsFor k (T : Set ℝ²)).ncard
    ∑ p ∈ T, d p = 2 * t 2 + 3 * t 3 + 4 * t 4

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1.H2 := by
  classical
  intro facets arcs incidences T hT h5
  let C := T.powerset.filter (fun U => ∃ a b c : ℝ,
    (∀ p ∈ T, a * p 0 + b * p 1 + c ≠ 0) ∧
    U = T.filter (fun p => 0 < a * p 0 + b * p 1 + c))
  let side := fun (U : Finset ℝ²) (p : ℝ²) =>
    (if p ∈ U then U.erase p else insert p U) ∈ C
  let d := fun p : ℝ² => ((T.erase p).image (fun q => affineSpan ℝ {p, q})).card
  let t := fun k => (linesWithPointsFor k (T : Set ℝ²)).ncard
  have hf : ∀ U ∈ C, 3 ≤ (T.filter (side U)).card := facets T hT h5
  have ha : ∀ p ∈ T, (C.filter (fun U => side U p)).card ≤ 4 * d p := arcs T hT h5
  have hi : ∑ p ∈ T, d p = 2 * t 2 + 3 * t 3 + 4 * t 4 := incidences T hT h5
  have hC : { U : Finset ℝ² | ∃ a b c : ℝ,
      (∀ p ∈ T, a * p 0 + b * p 1 + c ≠ 0) ∧
      U = T.filter (fun p => 0 < a * p 0 + b * p 1 + c) } = (C : Set _) := by
    ext U
    simp only [C, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset, Set.mem_setOf_eq]
    constructor
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨a, b, c, _, rfl⟩ := h
      exact Finset.filter_subset _ _
    · exact And.right
  dsimp only
  rw [hC, Set.ncard_coe_finset]
  calc
    3 * C.card = ∑ _U ∈ C, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ U ∈ C, (T.filter (side U)).card := Finset.sum_le_sum hf
    _ = ∑ p ∈ T, (C.filter (fun U => side U p)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ T, 4 * d p := Finset.sum_le_sum ha
    _ = 4 * (2 * t 2 + 3 * t 3 + 4 * t 4) := by rw [← Finset.mul_sum, hi]

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1_H2_R1
