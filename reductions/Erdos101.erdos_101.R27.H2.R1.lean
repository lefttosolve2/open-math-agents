import OMAReductions.R_Erdos101_erdos_101_R27
import Mathlib

-- Reduction Erdos101.erdos_101.R27.H2.R1 of step Erdos101.erdos_101.R27.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos101_erdos_101_R27.H2` by the edge density of the `(1, 1, 2)` bipolar
chord-matching core `B'` inside the pole product `PL × PR`:
- `H1`: dense pole-graph regime where at least half of all pole pairs in `PL × PR` span a
  four-point line in `B'`.
- `H2`: sparse pole-graph regime where strictly fewer than half of all pole pairs in `PL × PR`
  span a four-point line in `B'`.
-/

namespace OMA.R_Erdos101_erdos_101_R27_H2_R1

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Dense pole-graph regime: at least half of all pole pairs `(x, y) ∈ PL × PR` span a line in
the `(1, 1, 2)` bipolar chord-matching core `B'`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S PL PR C : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      PL ⊆ S → PR ⊆ S → C ⊆ S →
      Disjoint PL PR → Disjoint PL C → Disjoint PR C → B' ⊆ B →
      (3 * ε / 32) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      (3 * ε / 32) * (S.card : ℝ) ≤ (PL.card : ℝ) →
      (3 * ε / 32) * (S.card : ℝ) ≤ (PR.card : ℝ) →
      (3 * ε / 16) * (S.card : ℝ) ≤ (C.card : ℝ) →
      B'.card ≤ PL.card * PR.card →
      2 * B'.card ≤ C.card * (C.card - 1) →
      (∀ L ∈ B',
        (PL.filter (fun p => p ∈ L)).card = 1 ∧
        (PR.filter (fun p => p ∈ L)).card = 1 ∧
        (C.filter (fun p => p ∈ L)).card = 2) →
      (∀ p ∈ PL ∪ PR ∪ C,
        (3 * ε / 32) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ x ∈ PL ∪ PR,
        2 * (B'.filter (fun L => x ∈ L)).card ≤ C.card ∧
        ∀ L₁ ∈ B', ∀ L₂ ∈ B', L₁ ≠ L₂ → x ∈ L₁ → x ∈ L₂ →
          Disjoint (C.filter (fun p => p ∈ L₁)) (C.filter (fun p => p ∈ L₂))) →
      (1 / 2 : ℝ) * ((PL.card : ℝ) * (PR.card : ℝ)) ≤ (B'.card : ℝ) →
      False

/-- Sparse pole-graph regime: strictly fewer than half of all pole pairs `(x, y) ∈ PL × PR`
span a line in the `(1, 1, 2)` bipolar chord-matching core `B'`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S PL PR C : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      PL ⊆ S → PR ⊆ S → C ⊆ S →
      Disjoint PL PR → Disjoint PL C → Disjoint PR C → B' ⊆ B →
      (3 * ε / 32) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      (3 * ε / 32) * (S.card : ℝ) ≤ (PL.card : ℝ) →
      (3 * ε / 32) * (S.card : ℝ) ≤ (PR.card : ℝ) →
      (3 * ε / 16) * (S.card : ℝ) ≤ (C.card : ℝ) →
      B'.card ≤ PL.card * PR.card →
      2 * B'.card ≤ C.card * (C.card - 1) →
      (∀ L ∈ B',
        (PL.filter (fun p => p ∈ L)).card = 1 ∧
        (PR.filter (fun p => p ∈ L)).card = 1 ∧
        (C.filter (fun p => p ∈ L)).card = 2) →
      (∀ p ∈ PL ∪ PR ∪ C,
        (3 * ε / 32) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ x ∈ PL ∪ PR,
        2 * (B'.filter (fun L => x ∈ L)).card ≤ C.card ∧
        ∀ L₁ ∈ B', ∀ L₂ ∈ B', L₁ ≠ L₂ → x ∈ L₁ → x ∈ L₂ →
          Disjoint (C.filter (fun p => p ∈ L₁)) (C.filter (fun p => p ∈ L₂))) →
      (B'.card : ℝ) < (1 / 2 : ℝ) * ((PL.card : ℝ) * (PR.card : ℝ)) →
      False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R27.H2 := by
  intro h1 h2
  dsimp only [H1, H2, OMA.R_Erdos101_erdos_101_R27.H2] at h1 h2 ⊢
  intro ε hε0 hε12
  obtain ⟨N1, hN1⟩ := h1 ε hε0 hε12
  obtain ⟨N2, hN2⟩ := h2 ε hε0 hε12
  refine ⟨max N1 N2, ?_⟩
  intro S PL PR C B B' hN hnc hB hpair hgt hPLS hPRS hCS hLR hLC hRC hB'B hB'card
    hPLcard hPRcard hCcard hLRpack hCpack h112 hdeg hmatch
  by_cases h : (1 / 2 : ℝ) * ((PL.card : ℝ) * (PR.card : ℝ)) ≤ (B'.card : ℝ)
  · exact hN1 S PL PR C B B' ((le_max_left N1 N2).trans hN) hnc hB hpair hgt hPLS hPRS hCS
      hLR hLC hRC hB'B hB'card hPLcard hPRcard hCcard hLRpack hCpack h112 hdeg hmatch h
  · exact hN2 S PL PR C B B' ((le_max_right N1 N2).trans hN) hnc hB hpair hgt hPLS hPRS hCS
      hLR hLC hRC hB'B hB'card hPLcard hPRcard hCcard hLRpack hCpack h112 hdeg hmatch
      (lt_of_not_ge h)

end OMA.R_Erdos101_erdos_101_R27_H2_R1
