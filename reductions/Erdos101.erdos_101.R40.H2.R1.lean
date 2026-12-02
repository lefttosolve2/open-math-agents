import OMAReductions.R_Erdos101_erdos_101_R40
import Mathlib

-- Reduction Erdos101.erdos_101.R40.H2.R1 of step Erdos101.erdos_101.R40.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos101_erdos_101_R40.H2` into:
- `H1`: affine slope-intercept normalization of dual line covectors `(aL, bL, cL)`, extracting a
  dense subfamily `B' ⊆ B` with `(ε / 2) * |S| ^ 2 < |B'|` and slope-intercept maps `(m, d)` on
  which every `L ∈ B'` is either uniformly non-vertical (`p 1 = m L * p 0 + d L`) or uniformly
  non-horizontal (`p 0 = m L * p 1 + d L`);
- `H2`: normalized dual slope-intercept contradiction core asserting that no arbitrarily large
  five-free planar set `S` supports such a dense affine-normalized subfamily `B' ⊆ B` together with
  the Cramer-Cayley `3x3` concurrency characterization.
-/

namespace OMA.R_Erdos101_erdos_101_R40_H2_R1

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Extraction of a dense uniformly non-vertical or uniformly non-horizontal slope-intercept
subfamily `B' ⊆ B` from exact dual line covectors `(aL, bL, cL)`. -/
def H1 : Prop :=
  ∀ (ε : ℝ) (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (aL bL cL : AffineSubspace ℝ ℝ² → ℝ),
    ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
    (∀ L ∈ B,
      0 < (aL L) ^ 2 + (bL L) ^ 2 ∧
      ∀ p : ℝ², p ∈ L ↔ aL L * p 0 + bL L * p 1 + cL L = 0) →
    ∃ (B' : Finset (AffineSubspace ℝ ℝ²)) (m d : AffineSubspace ℝ ℝ² → ℝ),
      B' ⊆ B ∧
      (ε / 2) * (S.card : ℝ) ^ 2 < (B'.card : ℝ) ∧
      ((∀ L ∈ B', ∀ p : ℝ², p ∈ L ↔ p 1 = m L * p 0 + d L) ∨
       (∀ L ∈ B', ∀ p : ℝ², p ∈ L ↔ p 0 = m L * p 1 + d L))

/-- Contradiction core with a dense affine-normalized subfamily `B' ⊆ B` and dual covectors
`(aL, bL, cL)` satisfying the Cramer-Cayley concurrency law. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²))
      (aL bL cL m d : AffineSubspace ℝ ℝ² → ℝ),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      B' ⊆ B →
      (ε / 2) * (S.card : ℝ) ^ 2 < (B'.card : ℝ) →
      ((∀ L ∈ B', ∀ p : ℝ², p ∈ L ↔ p 1 = m L * p 0 + d L) ∨
       (∀ L ∈ B', ∀ p : ℝ², p ∈ L ↔ p 0 = m L * p 1 + d L)) →
      (∀ L ∈ B,
        0 < (aL L) ^ 2 + (bL L) ^ 2 ∧
        ∀ p : ℝ², p ∈ L ↔ aL L * p 0 + bL L * p 1 + cL L = 0) →
      (∀ L₁ ∈ B, ∀ L₂ ∈ B,
        L₁ ≠ L₂ → aL L₁ * bL L₂ - aL L₂ * bL L₁ = 0 →
        ∀ p : ℝ², ¬ (p ∈ L₁ ∧ p ∈ L₂)) →
      (∀ L₁ ∈ B, ∀ L₂ ∈ B,
        aL L₁ * bL L₂ - aL L₂ * bL L₁ ≠ 0 →
        ∃ p : ℝ², p ∈ L₁ ∧ p ∈ L₂ ∧
          (∀ q : ℝ², q ∈ L₁ → q ∈ L₂ → q = p) ∧
          (aL L₁ * bL L₂ - aL L₂ * bL L₁) * p 0 = bL L₁ * cL L₂ - bL L₂ * cL L₁ ∧
          (aL L₁ * bL L₂ - aL L₂ * bL L₁) * p 1 = cL L₁ * aL L₂ - cL L₂ * aL L₁ ∧
          ∀ L₃ ∈ B,
            (p ∈ L₃ ↔
              aL L₁ * (bL L₂ * cL L₃ - bL L₃ * cL L₂) -
                bL L₁ * (aL L₂ * cL L₃ - aL L₃ * cL L₂) +
                cL L₁ * (aL L₂ * bL L₃ - aL L₃ * bL L₂) = 0)) →
      False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R40.H2 := by
  intro h1 h2 ε hε0 hε12
  obtain ⟨N, hN⟩ := h2 ε hε0 hε12
  refine ⟨N, fun S B aL bL cL hSN hnc hB hpair hgt hrep hpar hcram => ?_⟩
  obtain ⟨B', m, d, hB'sub, hB'gt, hnorm⟩ := h1 ε S B aL bL cL hgt hrep
  exact hN S B B' aL bL cL m d hSN hnc hB hpair hgt hB'sub hB'gt hnorm hrep hpar hcram

end OMA.R_Erdos101_erdos_101_R40_H2_R1
