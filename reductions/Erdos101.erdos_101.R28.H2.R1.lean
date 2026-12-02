import OMAReductions.R_Erdos101_erdos_101_R28
import Mathlib

-- Reduction Erdos101.erdos_101.R28.H2.R1 of step Erdos101.erdos_101.R28.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos101_erdos_101_R28.H2` by the relative width of the middle betweenness gap
`[q1 L, q2 L]` inside the full segment `[q0 L, q3 L]` measured under the injective linear
functional `p 0 + c * p 1`:
- `H1`: wide-middle-gap regime where at least half of all four-point lines in `B` satisfy
  `1 / 3 ≤ t2 - t1` (middle interval covers at least one-third of the total span).
- `H2`: narrow-middle-gap regime where strictly fewer than half of all four-point lines in `B`
  satisfy `1 / 3 ≤ t2 - t1`.
-/

namespace OMA.R_Erdos101_erdos_101_R28_H2_R1

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Wide-middle-gap regime: at least half of all four-point lines `L ∈ B` have their middle
interval `[q1 L, q2 L]` spanning at least one-third of `[q0 L, q3 L]`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (c : ℝ) (q0 q1 q2 q3 : AffineSubspace ℝ ℝ² → ℝ²),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      Set.InjOn (fun p : ℝ² => p 0 + c * p 1) (S : Set ℝ²) →
      (∀ L ∈ B,
        S.filter (fun p => p ∈ L) = {q0 L, q1 L, q2 L, q3 L} ∧
        (q0 L) 0 + c * (q0 L) 1 < (q1 L) 0 + c * (q1 L) 1 ∧
        (q1 L) 0 + c * (q1 L) 1 < (q2 L) 0 + c * (q2 L) 1 ∧
        (q2 L) 0 + c * (q2 L) 1 < (q3 L) 0 + c * (q3 L) 1 ∧
        ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧
          AffineMap.lineMap (q0 L) (q3 L) t₁ = q1 L ∧
          AffineMap.lineMap (q0 L) (q3 L) t₂ = q2 L) →
      (∀ p ∈ S,
        let LeftP := S.filter (fun x => x 0 + c * x 1 < p 0 + c * p 1)
        let RightP := S.filter (fun x => p 0 + c * p 1 < x 0 + c * x 1)
        LeftP.card + RightP.card + 1 = S.card ∧
        3 * (B.filter (fun L => q0 L = p)).card ≤ RightP.card ∧
        3 * (B.filter (fun L => q3 L = p)).card ≤ LeftP.card ∧
        2 * (B.filter (fun L => q1 L = p)).card ≤ RightP.card ∧
        (B.filter (fun L => q1 L = p)).card ≤ LeftP.card ∧
        2 * (B.filter (fun L => q2 L = p)).card ≤ LeftP.card ∧
        (B.filter (fun L => q2 L = p)).card ≤ RightP.card) →
      (1 / 2 : ℝ) * (B.card : ℝ) ≤
        ((B.filter (fun L =>
          ((q3 L) 0 + c * (q3 L) 1) - ((q0 L) 0 + c * (q0 L) 1) ≤
          3 * (((q2 L) 0 + c * (q2 L) 1) - ((q1 L) 0 + c * (q1 L) 1)))).card : ℝ) →
      False

/-- Narrow-middle-gap regime: strictly fewer than half of all four-point lines `L ∈ B` have
their middle interval `[q1 L, q2 L]` spanning at least one-third of `[q0 L, q3 L]`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (c : ℝ) (q0 q1 q2 q3 : AffineSubspace ℝ ℝ² → ℝ²),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      Set.InjOn (fun p : ℝ² => p 0 + c * p 1) (S : Set ℝ²) →
      (∀ L ∈ B,
        S.filter (fun p => p ∈ L) = {q0 L, q1 L, q2 L, q3 L} ∧
        (q0 L) 0 + c * (q0 L) 1 < (q1 L) 0 + c * (q1 L) 1 ∧
        (q1 L) 0 + c * (q1 L) 1 < (q2 L) 0 + c * (q2 L) 1 ∧
        (q2 L) 0 + c * (q2 L) 1 < (q3 L) 0 + c * (q3 L) 1 ∧
        ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧
          AffineMap.lineMap (q0 L) (q3 L) t₁ = q1 L ∧
          AffineMap.lineMap (q0 L) (q3 L) t₂ = q2 L) →
      (∀ p ∈ S,
        let LeftP := S.filter (fun x => x 0 + c * x 1 < p 0 + c * p 1)
        let RightP := S.filter (fun x => p 0 + c * p 1 < x 0 + c * x 1)
        LeftP.card + RightP.card + 1 = S.card ∧
        3 * (B.filter (fun L => q0 L = p)).card ≤ RightP.card ∧
        3 * (B.filter (fun L => q3 L = p)).card ≤ LeftP.card ∧
        2 * (B.filter (fun L => q1 L = p)).card ≤ RightP.card ∧
        (B.filter (fun L => q1 L = p)).card ≤ LeftP.card ∧
        2 * (B.filter (fun L => q2 L = p)).card ≤ LeftP.card ∧
        (B.filter (fun L => q2 L = p)).card ≤ RightP.card) →
      ((B.filter (fun L =>
        ((q3 L) 0 + c * (q3 L) 1) - ((q0 L) 0 + c * (q0 L) 1) ≤
        3 * (((q2 L) 0 + c * (q2 L) 1) - ((q1 L) 0 + c * (q1 L) 1)))).card : ℝ) <
        (1 / 2 : ℝ) * (B.card : ℝ) →
      False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R28.H2 := by
  intro h1 h2
  dsimp only [H1, H2, OMA.R_Erdos101_erdos_101_R28.H2] at h1 h2 ⊢
  intro ε hε0 hε12
  obtain ⟨N1, hN1⟩ := h1 ε hε0 hε12
  obtain ⟨N2, hN2⟩ := h2 ε hε0 hε12
  refine ⟨max N1 N2, ?_⟩
  intro S B c q0 q1 q2 q3 hN hnc hB hpair hgt hinj hquad hdir
  by_cases h : (1 / 2 : ℝ) * (B.card : ℝ) ≤
      ((B.filter (fun L =>
        ((q3 L) 0 + c * (q3 L) 1) - ((q0 L) 0 + c * (q0 L) 1) ≤
        3 * (((q2 L) 0 + c * (q2 L) 1) - ((q1 L) 0 + c * (q1 L) 1)))).card : ℝ)
  · exact hN1 S B c q0 q1 q2 q3 ((le_max_left N1 N2).trans hN) hnc hB hpair hgt hinj hquad
      hdir h
  · exact hN2 S B c q0 q1 q2 q3 ((le_max_right N1 N2).trans hN) hnc hB hpair hgt hinj hquad
      hdir (lt_of_not_ge h)

end OMA.R_Erdos101_erdos_101_R28_H2_R1
