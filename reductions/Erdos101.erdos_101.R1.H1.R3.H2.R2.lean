import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3
import Mathlib

/-!
# Melchior's inequality for the three-pencil configuration (`Erdos101.R1.H1.R3.H2.R2`)

The step concerns a planar set `S` with no five collinear points in which every point of a
dense subset `W` lies on linearly many four-point lines, three of them through fixed points
`q1, q2, q3`.

`H1` is the consequence of Melchior's inequality for such sets: with no five points on a line,
there are at most as many four-point lines as two-point (ordinary) lines. In the configuration
of the step the four-point lines through the points of `W` number at least a constant times
`|S|^2`, so `H1` supplies quadratically many ordinary lines as well.

`H2` is the step with that inequality available as a premise. The glue raises the threshold to
`|S| ≥ 5`, where `H1` applies, and discharges the premise.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The three-pencil step with Melchior's inequality for `S` as a premise. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard →
      η * S.card ≤ W.card →
      ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P1 := W.image (fun p => line[ℝ, q1, p])
        let P2 := W.image (fun p => line[ℝ, q2, p])
        let P3 := W.image (fun p => line[ℝ, q3, p])
        Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
        η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
        (∀ L ∈ P1, (W.filter (fun p => line[ℝ, q1, p] = L)).card ≤ 3) →
        (∀ L ∈ P2, (W.filter (fun p => line[ℝ, q2, p] = L)).card ≤ 3) →
        (∀ L ∈ P3, (W.filter (fun p => line[ℝ, q3, p] = L)).card ≤ 3) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3.H2 := by
  intro h1 h2 η hη
  obtain ⟨d, c, hc, N, h⟩ := h2 η hη
  refine ⟨d, c, hc, max N 5, ?_⟩
  intro S W hN hWS hcap
  exact h S W (le_trans (le_max_left N 5) hN) hWS hcap
    (h1 S (le_trans (le_max_right N 5) hN) hcap)

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2
