import OMAReductions.R_Erdos101_erdos_101_R30
import Mathlib

-- Reduction Erdos101.erdos_101.R30.H2.R1 of step Erdos101.erdos_101.R30.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos101_erdos_101_R30.H2` by whether rich off-`S` ghost points of multiplicity
at least `3` carry at least half of all off-`S` transverse line crossings `Cross`:
- `H1`: rich-ghost dominated regime where ghost points `z ∈ Ghost` with
  `3 ≤ (B.filter (fun L => z ∈ L)).card` account for at least half of `Cross.card`.
- `H2`: simple-crossing dominated regime where ghost points of multiplicity at least `3`
  account for strictly less than half of `Cross.card` (so multiplicity-2 crossings dominate).
-/

namespace OMA.R_Erdos101_erdos_101_R30_H2_R1

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Rich-ghost dominated regime: off-`S` ghost points of multiplicity at least `3` account for
at least half of all off-`S` transverse line crossings `Cross`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S Ghost : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (Cross : Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²))
      (g : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → ℝ²),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      Cross ⊆ B ×ˢ B →
      Disjoint Ghost S →
      (∀ lm ∈ Cross,
        lm.1 ≠ lm.2 ∧ g lm ∈ Ghost ∧
        (∀ w : ℝ², (w ∈ lm.1 ∧ w ∈ lm.2) ↔ w = g lm)) →
      (∀ L₁ ∈ B, B.card ≤ 2 * (B.filter (fun L₂ => (L₁, L₂) ∈ Cross)).card) →
      B.card * B.card ≤ 2 * Cross.card →
      8 * ε ^ 2 * (S.card : ℝ) ^ 2 < (Ghost.card : ℝ) →
      (∀ z ∈ Ghost,
        2 ≤ (B.filter (fun L => z ∈ L)).card ∧
        4 * (B.filter (fun L => z ∈ L)).card ≤ S.card) →
      (∑ z ∈ Ghost,
        (B.filter (fun L => z ∈ L)).card * ((B.filter (fun L => z ∈ L)).card - 1) =
        Cross.card) →
      Cross.card ≤
        2 * ∑ z ∈ Ghost.filter (fun z => 3 ≤ (B.filter (fun L => z ∈ L)).card),
          (B.filter (fun L => z ∈ L)).card * ((B.filter (fun L => z ∈ L)).card - 1) →
      False

/-- Simple-crossing dominated regime: off-`S` ghost points of multiplicity at least `3` account
for strictly less than half of `Cross.card`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S Ghost : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (Cross : Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²))
      (g : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → ℝ²),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      Cross ⊆ B ×ˢ B →
      Disjoint Ghost S →
      (∀ lm ∈ Cross,
        lm.1 ≠ lm.2 ∧ g lm ∈ Ghost ∧
        (∀ w : ℝ², (w ∈ lm.1 ∧ w ∈ lm.2) ↔ w = g lm)) →
      (∀ L₁ ∈ B, B.card ≤ 2 * (B.filter (fun L₂ => (L₁, L₂) ∈ Cross)).card) →
      B.card * B.card ≤ 2 * Cross.card →
      8 * ε ^ 2 * (S.card : ℝ) ^ 2 < (Ghost.card : ℝ) →
      (∀ z ∈ Ghost,
        2 ≤ (B.filter (fun L => z ∈ L)).card ∧
        4 * (B.filter (fun L => z ∈ L)).card ≤ S.card) →
      (∑ z ∈ Ghost,
        (B.filter (fun L => z ∈ L)).card * ((B.filter (fun L => z ∈ L)).card - 1) =
        Cross.card) →
      2 * ∑ z ∈ Ghost.filter (fun z => 3 ≤ (B.filter (fun L => z ∈ L)).card),
        (B.filter (fun L => z ∈ L)).card * ((B.filter (fun L => z ∈ L)).card - 1) <
        Cross.card →
      False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R30.H2 := by
  intro h1 h2
  dsimp only [H1, H2, OMA.R_Erdos101_erdos_101_R30.H2] at h1 h2 ⊢
  intro ε hε0 hε12
  obtain ⟨N1, hN1⟩ := h1 ε hε0 hε12
  obtain ⟨N2, hN2⟩ := h2 ε hε0 hε12
  refine ⟨max N1 N2, ?_⟩
  intro S Ghost B Cross g hN hnc hB hpair hgt hCrossSub hDisj hCrossMem hLineCross
    hCrossSq hGhostCard hGhostDeg hGhostSum
  by_cases h :
      Cross.card ≤
        2 * ∑ z ∈ Ghost.filter (fun z => 3 ≤ (B.filter (fun L => z ∈ L)).card),
          (B.filter (fun L => z ∈ L)).card * ((B.filter (fun L => z ∈ L)).card - 1)
  · exact hN1 S Ghost B Cross g ((le_max_left N1 N2).trans hN) hnc hB hpair hgt hCrossSub
      hDisj hCrossMem hLineCross hCrossSq hGhostCard hGhostDeg hGhostSum h
  · exact hN2 S Ghost B Cross g ((le_max_right N1 N2).trans hN) hnc hB hpair hgt hCrossSub
      hDisj hCrossMem hLineCross hCrossSq hGhostCard hGhostDeg hGhostSum (lt_of_not_ge h)

end OMA.R_Erdos101_erdos_101_R30_H2_R1
