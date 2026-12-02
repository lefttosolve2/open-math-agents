import OMAReductions.R_Erdos101_erdos_101_R43
import Mathlib

-- Reduction Erdos101.erdos_101.R43.H1.R1 of step Erdos101.erdos_101.R43.H1
-- Credit: @LiJiaHua1024

/-!
Splits the ordered four-point Stewart-Apollonius framework into geometric collinear
ordering and the algebraic squared-distance identity, discharging the universal
four-distance linear syzygy unconditionally:
- `H1`: ordered collinear parameterization `(q₀, q₁, q₂, q₃, lam₁, lam₂)` with
  `0 < lam₁ < lam₂ < 1` and non-degenerate endpoint span on every four-point line;
- `H2`: pointwise Stewart-Apollonius squared-distance identity for `AffineMap.lineMap`
  in the Euclidean plane from an arbitrary apex `z`.
-/

namespace OMA.R_Erdos101_erdos_101_R43_H1_R1

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Ordered four-point collinear parameterization on every line in `B`: exact partition
into four distinct points with strictly ordered barycentric ratios `0 < lam₁ < lam₂ < 1`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (q₀ q₁ q₂ q₃ : AffineSubspace ℝ ℝ² → ℝ²) (lam₁ lam₂ : AffineSubspace ℝ ℝ² → ℝ),
      ∀ L ∈ B,
        S.filter (fun p => p ∈ L) = {q₀ L, q₁ L, q₂ L, q₃ L} ∧
        0 < lam₁ L ∧ lam₁ L < lam₂ L ∧ lam₂ L < 1 ∧
        AffineMap.lineMap (q₀ L) (q₃ L) (lam₁ L) = q₁ L ∧
        AffineMap.lineMap (q₀ L) (q₃ L) (lam₂ L) = q₂ L ∧
        0 < (q₃ L 0 - q₀ L 0) ^ 2 + (q₃ L 1 - q₀ L 1) ^ 2

/-- Pointwise Stewart-Apollonius squared-distance identity along `AffineMap.lineMap`
from any apex `z` in the plane. -/
def H2 : Prop :=
  ∀ (a b c z : ℝ²) (t : ℝ),
    AffineMap.lineMap a b t = c →
    (c 0 - z 0) ^ 2 + (c 1 - z 1) ^ 2 =
      (1 - t) * ((a 0 - z 0) ^ 2 + (a 1 - z 1) ^ 2) +
        t * ((b 0 - z 0) ^ 2 + (b 1 - z 1) ^ 2) -
        t * (1 - t) * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R43.H1 := by
  intro h1 h2 S B hB
  obtain ⟨q₀, q₁, q₂, q₃, lam₁, lam₂, hord⟩ := h1 S B hB
  refine ⟨q₀, q₁, q₂, q₃, lam₁, lam₂, fun L hL => ?_⟩
  obtain ⟨hfilt, hl1, hl12, hl2, hlm1, hlm2, hspan⟩ := hord L hL
  refine ⟨hfilt, hl1, hl12, hl2, hlm1, hlm2, hspan, fun z => ?_⟩
  have hs1 := h2 (q₀ L) (q₃ L) (q₁ L) z (lam₁ L) hlm1
  have hs2 := h2 (q₀ L) (q₃ L) (q₂ L) z (lam₂ L) hlm2
  refine ⟨hs1, hs2, ?_⟩
  rw [hs1, hs2]
  ring

end OMA.R_Erdos101_erdos_101_R43_H1_R1
