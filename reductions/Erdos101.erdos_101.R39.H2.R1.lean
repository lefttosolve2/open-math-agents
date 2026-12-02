import OMAReductions.R_Erdos101_erdos_101_R39
import Mathlib

-- Reduction Erdos101.erdos_101.R39.H2.R1 of step Erdos101.erdos_101.R39.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos101_erdos_101_R39.H2` into:
- `H1`: cross-ratio regime dichotomy at threshold `2`, extracting a dense subfamily `B' ⊆ B` with
  `(ε / 2) * |S| ^ 2 < |B'|` on which either `χ L ≤ 2` everywhere or `2 < χ L` everywhere;
- `H2`: single-regime Chasles cross-ratio contradiction core asserting that no arbitrarily large
  five-free planar set `S` supports such a dense single-regime subfamily `B' ⊆ B` obeying Chasles
  projective invariance and the canonical external ray-area cross-ratio law.
-/

namespace OMA.R_Erdos101_erdos_101_R39_H2_R1

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Pigeonhole dichotomy on the cross-ratio spectrum `χ : B → (1, ∞)` at threshold `2`. -/
def H1 : Prop :=
  ∀ (ε : ℝ) (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (χ : AffineSubspace ℝ ℝ² → ℝ),
    ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
    ∃ B' : Finset (AffineSubspace ℝ ℝ²),
      B' ⊆ B ∧
      (ε / 2) * (S.card : ℝ) ^ 2 < (B'.card : ℝ) ∧
      ((∀ L ∈ B', χ L ≤ 2) ∨ (∀ L ∈ B', 2 < χ L))

/-- Single-regime Chasles cross-ratio contradiction core on a dense subfamily `B' ⊆ B`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²))
      (q₀ q₁ q₂ q₃ : AffineSubspace ℝ ℝ² → ℝ²) (χ : AffineSubspace ℝ ℝ² → ℝ),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      B' ⊆ B →
      (ε / 2) * (S.card : ℝ) ^ 2 < (B'.card : ℝ) →
      ((∀ L ∈ B', χ L ≤ 2) ∨ (∀ L ∈ B', 2 < χ L)) →
      (∀ (o u v u' v' a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ²) (r₀ r₁ r₂ r₃ s₀ s₁ s₂ s₃ : ℝ),
        u ≠ v → u' ≠ v' →
        o ∉ line[ℝ, u, v] → o ∉ line[ℝ, u', v'] →
        a₀ = AffineMap.lineMap u v r₀ →
        a₁ = AffineMap.lineMap u v r₁ →
        a₂ = AffineMap.lineMap u v r₂ →
        a₃ = AffineMap.lineMap u v r₃ →
        b₀ = AffineMap.lineMap u' v' s₀ →
        b₁ = AffineMap.lineMap u' v' s₁ →
        b₂ = AffineMap.lineMap u' v' s₂ →
        b₃ = AffineMap.lineMap u' v' s₃ →
        b₀ ≠ o → b₁ ≠ o → b₂ ≠ o → b₃ ≠ o →
        b₀ ∈ line[ℝ, o, a₀] → b₁ ∈ line[ℝ, o, a₁] →
        b₂ ∈ line[ℝ, o, a₂] → b₃ ∈ line[ℝ, o, a₃] →
        ((r₂ - r₀) * (r₃ - r₁)) * ((s₂ - s₁) * (s₃ - s₀)) =
          ((r₂ - r₁) * (r₃ - r₀)) * ((s₂ - s₀) * (s₃ - s₁))) →
      (∀ L ∈ B',
        S.filter (fun p => p ∈ L) = {q₀ L, q₁ L, q₂ L, q₃ L} ∧
        1 < χ L ∧
        ∀ o : ℝ², o ∉ L →
          (((q₂ L) 0 - o 0) * ((q₁ L) 1 - o 1) - ((q₂ L) 1 - o 1) * ((q₁ L) 0 - o 0)) *
            (((q₃ L) 0 - o 0) * ((q₀ L) 1 - o 1) - ((q₃ L) 1 - o 1) * ((q₀ L) 0 - o 0)) ≠ 0 ∧
          (((q₂ L) 0 - o 0) * ((q₀ L) 1 - o 1) - ((q₂ L) 1 - o 1) * ((q₀ L) 0 - o 0)) *
            (((q₃ L) 0 - o 0) * ((q₁ L) 1 - o 1) - ((q₃ L) 1 - o 1) * ((q₁ L) 0 - o 0)) =
          χ L * ((((q₂ L) 0 - o 0) * ((q₁ L) 1 - o 1) - ((q₂ L) 1 - o 1) * ((q₁ L) 0 - o 0)) *
            (((q₃ L) 0 - o 0) * ((q₀ L) 1 - o 1) - ((q₃ L) 1 - o 1) * ((q₀ L) 0 - o 0)))) →
      False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R39.H2 := by
  intro h1 h2 ε hε0 hε12
  obtain ⟨N, hN⟩ := h2 ε hε0 hε12
  refine ⟨N, fun S B q₀ q₁ q₂ q₃ χ hSN hnc hB hpair hgt hchasles hcr => ?_⟩
  obtain ⟨B', hB'sub, hB'gt, hregime⟩ := h1 ε S B χ hgt
  exact hN S B B' q₀ q₁ q₂ q₃ χ hSN hnc hB hpair hgt hB'sub hB'gt hregime hchasles
    (fun L hL => hcr L (hB'sub hL))

end OMA.R_Erdos101_erdos_101_R39_H2_R1
