import OMAReductions.R_Erdos101_erdos_101_R26
import Mathlib

-- Reduction Erdos101.erdos_101.R26.H2.R1 of step Erdos101.erdos_101.R26.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos101_erdos_101_R26.H2` by the multiplicity of the off-`S` ghost intersections
in `Ghost` with respect to the full four-point line family `B`:
- `H1`: high triple-ghost regime where at least `(ε ^ 2 / 2) * |S| ^ 2` points of `Ghost` lie
  on at least `3` lines of `B`.
- `H2`: low triple-ghost regime where fewer than `(ε ^ 2 / 2) * |S| ^ 2` points of `Ghost` lie
  on at least `3` lines of `B` (leaving at least `(ε ^ 2 / 2) * |S| ^ 2` pure double crossings).
-/

namespace OMA.R_Erdos101_erdos_101_R26_H2_R1

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- High triple-ghost regime: at least `(ε ^ 2 / 2) * |S| ^ 2` off-`S` ghost points in `Ghost`
are incident to at least `3` four-point lines in `B`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S Ghost : Finset ℝ²) (B Ba Bb : Finset (AffineSubspace ℝ ℝ²)) (a b : ℝ²),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      a ∈ S → b ∈ S → a ≠ b →
      Ba = B.filter (fun L => a ∈ L ∧ b ∉ L) →
      Bb = B.filter (fun M => b ∈ M ∧ a ∉ M) →
      ε * (S.card : ℝ) ≤ (Ba.card : ℝ) →
      ε * (S.card : ℝ) ≤ (Bb.card : ℝ) →
      ((Ba ×ˢ Bb).filter (fun lm => ∃ q ∈ S, q ∈ lm.1 ∧ q ∈ lm.2)).card ≤ 3 * Ba.card →
      Disjoint Ghost S →
      ε ^ 2 * (S.card : ℝ) ^ 2 ≤ (Ghost.card : ℝ) →
      (∀ z ∈ Ghost, ∃ L ∈ Ba, ∃ M ∈ Bb, z ∈ L ∧ z ∈ M) →
      (ε ^ 2 / 2) * (S.card : ℝ) ^ 2 ≤
        ((Ghost.filter (fun z => 3 ≤ (B.filter (fun L => z ∈ L)).card)).card : ℝ) →
      False

/-- Low triple-ghost regime: fewer than `(ε ^ 2 / 2) * |S| ^ 2` off-`S` ghost points in `Ghost`
are incident to at least `3` four-point lines in `B`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S Ghost : Finset ℝ²) (B Ba Bb : Finset (AffineSubspace ℝ ℝ²)) (a b : ℝ²),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      a ∈ S → b ∈ S → a ≠ b →
      Ba = B.filter (fun L => a ∈ L ∧ b ∉ L) →
      Bb = B.filter (fun M => b ∈ M ∧ a ∉ M) →
      ε * (S.card : ℝ) ≤ (Ba.card : ℝ) →
      ε * (S.card : ℝ) ≤ (Bb.card : ℝ) →
      ((Ba ×ˢ Bb).filter (fun lm => ∃ q ∈ S, q ∈ lm.1 ∧ q ∈ lm.2)).card ≤ 3 * Ba.card →
      Disjoint Ghost S →
      ε ^ 2 * (S.card : ℝ) ^ 2 ≤ (Ghost.card : ℝ) →
      (∀ z ∈ Ghost, ∃ L ∈ Ba, ∃ M ∈ Bb, z ∈ L ∧ z ∈ M) →
      ((Ghost.filter (fun z => 3 ≤ (B.filter (fun L => z ∈ L)).card)).card : ℝ) <
        (ε ^ 2 / 2) * (S.card : ℝ) ^ 2 →
      False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R26.H2 := by
  intro h1 h2
  dsimp only [H1, H2, OMA.R_Erdos101_erdos_101_R26.H2] at h1 h2 ⊢
  intro ε hε0 hε12
  obtain ⟨N1, hN1⟩ := h1 ε hε0 hε12
  obtain ⟨N2, hN2⟩ := h2 ε hε0 hε12
  refine ⟨max N1 N2, ?_⟩
  intro S Ghost B Ba Bb a b hN hnc hB hpair hgt haS hbS hab hBa hBb hBa_card hBb_card
    hcross hdisj hGcard hGwit
  by_cases h : (ε ^ 2 / 2) * (S.card : ℝ) ^ 2 ≤
      ((Ghost.filter (fun z => 3 ≤ (B.filter (fun L => z ∈ L)).card)).card : ℝ)
  · exact hN1 S Ghost B Ba Bb a b ((le_max_left N1 N2).trans hN) hnc hB hpair hgt haS hbS hab
      hBa hBb hBa_card hBb_card hcross hdisj hGcard hGwit h
  · exact hN2 S Ghost B Ba Bb a b ((le_max_right N1 N2).trans hN) hnc hB hpair hgt haS hbS hab
      hBa hBb hBa_card hBb_card hcross hdisj hGcard hGwit (lt_of_not_ge h)

end OMA.R_Erdos101_erdos_101_R26_H2_R1
