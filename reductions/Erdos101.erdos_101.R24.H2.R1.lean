import OMAReductions.R_Erdos101_erdos_101_R24
import Mathlib

-- Reduction Erdos101.erdos_101.R24.H2.R1 of step Erdos101.erdos_101.R24.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos101_erdos_101_R24.H2` by the overlap between the heavy-pencil vertex set
`Hcen` and the `(2, 2)` chord-matched bipartite core `SL ∪ SR`:
- `H1`: high-overlap regime where at least `ε * |S|` heavy vertices lie inside `SL ∪ SR`.
- `H2`: low-overlap regime where fewer than `ε * |S|` heavy vertices lie inside `SL ∪ SR`
  (leaving at least `ε * |S|` heavy vertices outside the `(2, 2)` core).
-/

namespace OMA.R_Erdos101_erdos_101_R24_H2_R1

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- High-overlap regime: at least `ε * |S|` heavy-pencil vertices of `Hcen` lie inside the
`(2, 2)` chord-matched bipartite core `SL ∪ SR`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S Hcen SL SR : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      Hcen ⊆ S →
      (2 * ε) * (S.card : ℝ) ≤ (Hcen.card : ℝ) →
      (∀ a ∈ Hcen,
        (2 * ε) * (S.card : ℝ) ≤ ((B.filter (fun L => a ∈ L)).card : ℝ) ∧
        3 * (B.filter (fun L => a ∈ L)).card ≤ S.card - 1) →
      SL ⊆ S → SR ⊆ S → Disjoint SL SR → B' ⊆ B →
      (3 * ε / 16) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      2 * B'.card ≤ SL.card * (SL.card - 1) →
      2 * B'.card ≤ SR.card * (SR.card - 1) →
      4 * B'.card ≤ SL.card * SR.card →
      (∀ L ∈ B',
        (SL.filter (fun p => p ∈ L)).card = 2 ∧
        (SR.filter (fun p => p ∈ L)).card = 2) →
      (∀ p ∈ SL ∪ SR,
        (3 * ε / 16) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B.filter (fun L => ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
      ε * (S.card : ℝ) ≤ ((Hcen ∩ (SL ∪ SR)).card : ℝ) →
      False

/-- Low-overlap regime: fewer than `ε * |S|` heavy-pencil vertices of `Hcen` lie inside the
`(2, 2)` chord-matched bipartite core `SL ∪ SR`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S Hcen SL SR : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      Hcen ⊆ S →
      (2 * ε) * (S.card : ℝ) ≤ (Hcen.card : ℝ) →
      (∀ a ∈ Hcen,
        (2 * ε) * (S.card : ℝ) ≤ ((B.filter (fun L => a ∈ L)).card : ℝ) ∧
        3 * (B.filter (fun L => a ∈ L)).card ≤ S.card - 1) →
      SL ⊆ S → SR ⊆ S → Disjoint SL SR → B' ⊆ B →
      (3 * ε / 16) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      2 * B'.card ≤ SL.card * (SL.card - 1) →
      2 * B'.card ≤ SR.card * (SR.card - 1) →
      4 * B'.card ≤ SL.card * SR.card →
      (∀ L ∈ B',
        (SL.filter (fun p => p ∈ L)).card = 2 ∧
        (SR.filter (fun p => p ∈ L)).card = 2) →
      (∀ p ∈ SL ∪ SR,
        (3 * ε / 16) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B.filter (fun L => ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
      ((Hcen ∩ (SL ∪ SR)).card : ℝ) < ε * (S.card : ℝ) →
      False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R24.H2 := by
  intro h1 h2
  dsimp only [H1, H2, OMA.R_Erdos101_erdos_101_R24.H2] at h1 h2 ⊢
  intro ε hε0 hε12
  obtain ⟨N1, hN1⟩ := h1 ε hε0 hε12
  obtain ⟨N2, hN2⟩ := h2 ε hε0 hε12
  refine ⟨max N1 N2, ?_⟩
  intro S Hcen SL SR B B' hN hnc hB hpair hgt hHsub hHcard hHdeg hSL hSR hLR hB'B hB'card
    hLc hRc hcross h22 hdeg hbez
  by_cases h : ε * (S.card : ℝ) ≤ ((Hcen ∩ (SL ∪ SR)).card : ℝ)
  · exact hN1 S Hcen SL SR B B' ((le_max_left N1 N2).trans hN) hnc hB hpair hgt hHsub hHcard
      hHdeg hSL hSR hLR hB'B hB'card hLc hRc hcross h22 hdeg hbez h
  · exact hN2 S Hcen SL SR B B' ((le_max_right N1 N2).trans hN) hnc hB hpair hgt hHsub hHcard
      hHdeg hSL hSR hLR hB'B hB'card hLc hRc hcross h22 hdeg hbez (lt_of_not_ge h)

end OMA.R_Erdos101_erdos_101_R24_H2_R1
