import OMAReductions.R_Erdos101_erdos_101_R29
import Mathlib

-- Reduction Erdos101.erdos_101.R29.H2.R1 of step Erdos101.erdos_101.R29.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos101_erdos_101_R29.H2` by the size of the ultra-heavy pencil vertex set
`U = {p ∈ S : (8 * ε) * |S| ≤ |{L ∈ B : p ∈ L}|}` (points incident to at least twice the
average four-point line degree `4 * ε * |S|`):
- `H1`: concentrated high-degree pencil regime where `ε * |S| ≤ |U|`.
- `H2`: balanced-degree regime where `|U| < ε * |S|`.
-/

namespace OMA.R_Erdos101_erdos_101_R29_H2_R1

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Concentrated high-degree pencil regime: at least `ε * |S|` points of `S` lie on at least
`(8 * ε) * |S|` four-point lines of `B`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      (∀ (d : ℕ) (A : Finset ℝ²), A ⊆ S → 2 * A.card < (d + 1) * (d + 2) →
        ∃ P : MvPolynomial (Fin 2) ℝ,
          P ≠ 0 ∧ P.totalDegree ≤ d ∧
          (∀ a ∈ A, MvPolynomial.eval (fun i => a i) P = 0) ∧
          (B.filter (fun L => ∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) P = 0)).card ≤ d ∧
          (∀ L ∈ B, ¬ (∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) P = 0) →
            (S.filter (fun p => p ∈ L ∧ MvPolynomial.eval (fun i => p i) P = 0)).card ≤ d)) →
      ε * (S.card : ℝ) ≤
        ((S.filter (fun p => (8 * ε) * (S.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ))).card : ℝ) →
      False

/-- Balanced-degree regime: fewer than `ε * |S|` points of `S` lie on `(8 * ε) * |S|` or more
four-point lines of `B`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      (∀ (d : ℕ) (A : Finset ℝ²), A ⊆ S → 2 * A.card < (d + 1) * (d + 2) →
        ∃ P : MvPolynomial (Fin 2) ℝ,
          P ≠ 0 ∧ P.totalDegree ≤ d ∧
          (∀ a ∈ A, MvPolynomial.eval (fun i => a i) P = 0) ∧
          (B.filter (fun L => ∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) P = 0)).card ≤ d ∧
          (∀ L ∈ B, ¬ (∀ x : ℝ², x ∈ L → MvPolynomial.eval (fun i => x i) P = 0) →
            (S.filter (fun p => p ∈ L ∧ MvPolynomial.eval (fun i => p i) P = 0)).card ≤ d)) →
      ((S.filter (fun p => (8 * ε) * (S.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ))).card : ℝ) <
        ε * (S.card : ℝ) →
      False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R29.H2 := by
  intro h1 h2
  dsimp only [H1, H2, OMA.R_Erdos101_erdos_101_R29.H2] at h1 h2 ⊢
  intro ε hε0 hε12
  obtain ⟨N1, hN1⟩ := h1 ε hε0 hε12
  obtain ⟨N2, hN2⟩ := h2 ε hε0 hε12
  refine ⟨max N1 N2, ?_⟩
  intro S B hN hnc hB hpair hgt hbez
  by_cases h : ε * (S.card : ℝ) ≤
      ((S.filter (fun p => (8 * ε) * (S.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ))).card : ℝ)
  · exact hN1 S B ((le_max_left N1 N2).trans hN) hnc hB hpair hgt hbez h
  · exact hN2 S B ((le_max_right N1 N2).trans hN) hnc hB hpair hgt hbez (lt_of_not_ge h)

end OMA.R_Erdos101_erdos_101_R29_H2_R1
