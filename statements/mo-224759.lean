import Mathlib

/-!
# Spin expectation under real-space block averaging

MathOverflow question 224759 and Abdelmalek Abdesselam's answer 224951.
https://mathoverflow.net/questions/224759#224951

A block of side length s in the cubic lattice has s to the d sites. The coarse
spin is the block average divided by the positive scale factor. The normalized
coarse law is the pushforward of the original law under this block-spin map.
Under translation invariance, the original spin expectation equals the scale
factor times the coarse spin expectation. With power-law scaling, successive
block transformations compose by multiplying their side lengths.
-/

namespace OMA.S_mo_224759

open MeasureTheory

abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Configuration (d : ℕ) := Site d → ℝ

def blockSite {d s : ℕ} (z : Site d) (r : Fin d → Fin s) : Site d :=
  fun i => (s : ℤ) * z i + ((r i).val : ℤ)

noncomputable def blockSpin {d : ℕ} (s : ℕ) (scale : ℝ)
    (σ : Configuration d) (z : Site d) : ℝ :=
  (∑ r : Fin d → Fin s, σ (blockSite z r)) / ((s : ℝ) ^ d * scale)

theorem main :
    (∀ (d s : ℕ) (scale : ℝ) (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
      0 < s → 0 < scale →
      (∀ t : Site d, Measure.map (fun (σ : Configuration d) z => σ (z + t)) μ = μ) →
      (∀ z : Site d, Integrable (fun σ => σ z) μ) →
      ∀ x z : Site d, (∫ σ, σ x ∂μ) =
        scale * (∫ τ, τ z ∂(Measure.map (blockSpin s scale) μ))) ∧
    (∀ (d s t : ℕ) (a : ℝ) (μ : Measure (Configuration d)),
      Measure.map (blockSpin t ((t : ℝ) ^ a))
          (Measure.map (blockSpin s ((s : ℝ) ^ a)) μ) =
        Measure.map (blockSpin (t * s) ((↑(t * s) : ℝ) ^ a)) μ) := by
  sorry

end OMA.S_mo_224759
