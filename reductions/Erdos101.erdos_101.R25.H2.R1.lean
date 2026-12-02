import OMAReductions.R_Erdos101_erdos_101_R25
import Mathlib

-- Reduction Erdos101.erdos_101.R25.H2.R1 of step Erdos101.erdos_101.R25.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos101_erdos_101_R25.H2` by whether the `(1, 3)` pointed-triple core `(SA, SB, B')`
contains a dominant head fan covering at least half of `SB`:
- `H1`: dominant-fan regime where some head `a ∈ SA` satisfies `|SB| ≤ 6 * deg_{B'}(a)`.
- `H2`: dispersed-fan regime where every head `a ∈ SA` satisfies `6 * deg_{B'}(a) < |SB|`.
-/

namespace OMA.R_Erdos101_erdos_101_R25_H2_R1

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Dominant-fan regime: some head `a ∈ SA` has a disjoint triple fan in `B'` covering at least
half of the body set `SB`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S SA SB : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      SA ⊆ S → SB ⊆ S → Disjoint SA SB → B' ⊆ B →
      (ε / 8) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      (ε / 8) * (S.card : ℝ) ≤ (SA.card : ℝ) →
      (3 * ε / 8) * (S.card : ℝ) ≤ (SB.card : ℝ) →
      6 * B'.card ≤ SB.card * (SB.card - 1) →
      3 * B'.card ≤ SA.card * SB.card →
      (∀ L ∈ B',
        (SA.filter (fun p => p ∈ L)).card = 1 ∧
        (SB.filter (fun p => p ∈ L)).card = 3) →
      (∀ p ∈ SA ∪ SB,
        (ε / 8) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ a ∈ SA,
        3 * (B'.filter (fun L => a ∈ L)).card ≤ SB.card ∧
        ∀ L₁ ∈ B', ∀ L₂ ∈ B', L₁ ≠ L₂ → a ∈ L₁ → a ∈ L₂ →
          Disjoint (SB.filter (fun p => p ∈ L₁)) (SB.filter (fun p => p ∈ L₂))) →
      (∀ b ∈ SB, (B'.filter (fun L => b ∈ L)).card ≤ SA.card) →
      (∃ a ∈ SA, SB.card ≤ 6 * (B'.filter (fun L => a ∈ L)).card) →
      False

/-- Dispersed-fan regime: every head `a ∈ SA` has a triple fan covering strictly less than half
of the body set `SB`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S SA SB : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      SA ⊆ S → SB ⊆ S → Disjoint SA SB → B' ⊆ B →
      (ε / 8) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      (ε / 8) * (S.card : ℝ) ≤ (SA.card : ℝ) →
      (3 * ε / 8) * (S.card : ℝ) ≤ (SB.card : ℝ) →
      6 * B'.card ≤ SB.card * (SB.card - 1) →
      3 * B'.card ≤ SA.card * SB.card →
      (∀ L ∈ B',
        (SA.filter (fun p => p ∈ L)).card = 1 ∧
        (SB.filter (fun p => p ∈ L)).card = 3) →
      (∀ p ∈ SA ∪ SB,
        (ε / 8) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ a ∈ SA,
        3 * (B'.filter (fun L => a ∈ L)).card ≤ SB.card ∧
        ∀ L₁ ∈ B', ∀ L₂ ∈ B', L₁ ≠ L₂ → a ∈ L₁ → a ∈ L₂ →
          Disjoint (SB.filter (fun p => p ∈ L₁)) (SB.filter (fun p => p ∈ L₂))) →
      (∀ b ∈ SB, (B'.filter (fun L => b ∈ L)).card ≤ SA.card) →
      (∀ a ∈ SA, 6 * (B'.filter (fun L => a ∈ L)).card < SB.card) →
      False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R25.H2 := by
  intro h1 h2
  dsimp only [H1, H2, OMA.R_Erdos101_erdos_101_R25.H2] at h1 h2 ⊢
  intro ε hε0 hε12
  obtain ⟨N1, hN1⟩ := h1 ε hε0 hε12
  obtain ⟨N2, hN2⟩ := h2 ε hε0 hε12
  refine ⟨max N1 N2, ?_⟩
  intro S SA SB B B' hN hnc hB hpair hgt hSA hSB hAB hB'B hB'card
    hSAf hSBf hSBp hABp h13 hdeg hfan hray
  by_cases h : ∃ a ∈ SA, SB.card ≤ 6 * (B'.filter (fun L => a ∈ L)).card
  · exact hN1 S SA SB B B' ((le_max_left N1 N2).trans hN) hnc hB hpair hgt hSA hSB hAB hB'B
      hB'card hSAf hSBf hSBp hABp h13 hdeg hfan hray h
  · refine hN2 S SA SB B B' ((le_max_right N1 N2).trans hN) hnc hB hpair hgt hSA hSB hAB hB'B
      hB'card hSAf hSBf hSBp hABp h13 hdeg hfan hray ?_
    intro a ha
    exact lt_of_not_ge (fun hle => h ⟨a, ha, hle⟩)

end OMA.R_Erdos101_erdos_101_R25_H2_R1
