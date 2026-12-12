import Mathlib

namespace OMA.S_mo_182711

open MeasureTheory Set
open scoped ENNReal

/-- Lebesgue measure on the nonnegative half-line. The endpoint has measure zero. -/
noncomputable def positiveVolume : Measure ℝ :=
  volume.restrict (Ici (0 : ℝ))

/-- The positive-index Hardy matrix. Lean index `i` represents the integer `i+1`. -/
noncomputable def discreteKernel (i j : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.pi * ((i : ℝ) + (j : ℝ) + 2)))⁻¹

/-- The continuous Hardy kernel on the positive quadrant. -/
noncomputable def continuousKernel (x y : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.pi * (x + y)))⁻¹

/-- Upper bounds on the bilinear form of the discrete Hardy operator on the unit
ball of ℓ², expressed on nonnegative inputs. The positive kernel makes these
bounds equivalent to the ℓ² operator norm bounds. -/
def DiscreteBound (C : ℝ≥0∞) : Prop :=
  ∀ a b : ℕ → ℝ≥0∞, (∑' i, a i ^ 2) ≤ 1 → (∑' j, b j ^ 2) ≤ 1 →
    (∑' i, ∑' j, a i * b j * discreteKernel i j) ≤ C

/-- Upper bounds on the bilinear form of the continuous Hardy operator on the
unit ball of L², expressed on nonnegative inputs. The operator is zero on the
negative half-line, so only the nonnegative half-line enters this definition. -/
def ContinuousBound (C : ℝ≥0∞) : Prop :=
  ∀ f g : ℝ → ℝ≥0∞, Measurable f → Measurable g →
    (∫⁻ x, f x ^ 2 ∂positiveVolume) ≤ 1 →
    (∫⁻ y, g y ^ 2 ∂positiveVolume) ≤ 1 →
    (∫⁻ x, ∫⁻ y, f x * g y * continuousKernel x y ∂positiveVolume ∂positiveVolume) ≤ C

/-- MathOverflow 182711 asks for a transfer between the discrete and
continuous Hardy inequalities, including whether the continuous sharp norm
can be deduced from the discrete sharp norm. The sets of all admissible
bilinear bounds coincide, so the sharp value transfers in either direction. -/
theorem main : ∀ C : ℝ≥0∞, DiscreteBound C ↔ ContinuousBound C := by
  sorry

end OMA.S_mo_182711
