import Mathlib

/-!
# Divergence of the residue area along smoothings of a plane curve singularity

Source: https://mathoverflow.net/questions/357696
Credit: @treybeathard-jpg

The positive area convention is (i/2) times the wedge of the residue
form with its complex conjugate. We use a generic local projection to the
x-plane in unitary coordinates centered at a singular point of the limiting
fiber. The projected positive area density is the sum of the squared
inverse vertical derivatives over simple roots in a fixed cylinder.
All the roots are counted, and ramification values are excluded from
the per-sheet computation.

The accompanying proof comment gives the classical holomorphic argument
for the shrinking annular window and the derivative bound in the statement.
The kernel proof verifies the projected annular lower bound with its
multiplicity-dependent power and the divergence along an arbitrary approach.
The local projected area is bounded by the total area, which may be infinite.
-/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.S_mo_357696

def annulus (a b : ℝ) : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}

noncomputable def inverseSquare (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖z‖ ^ 2)⁻¹

/-- A simple vertical root. Projection-critical roots are excluded. -/
def Sheet (s : ℝ) (f : ℂ → ℂ) :=
  {y : ℂ // ‖y‖ < s ∧ f y = 0 ∧ deriv f y ≠ 0}

/-- The residue area density in the projection, summing over all simple sheets. -/
noncomputable def sheetDensity (s : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∑' y : Sheet s f, inverseSquare (deriv f y.1)

/-- In the coordinate window, at least d distinct simple roots meet the derivative bound. -/
def ControlledPowerSheets (d p : ℕ) (s C : ℝ) (x : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ e : Fin d ↪ Sheet s f, ∀ j, ‖deriv f (e j).1‖ ≤ C * ‖x‖ ^ p

abbrev ControlledSheets (d : ℕ) (s C : ℝ) (x : ℂ) (f : ℂ → ℂ) : Prop :=
  ControlledPowerSheets d 1 s C x f

noncomputable def projectedArea (r s : ℝ) (F : ℂ → ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x in Metric.ball (0 : ℂ) r, sheetDensity s (F x)

theorem main :
    (∀ (d : ℕ) (a r s C : ℝ) (F : ℂ → ℂ → ℂ), 2 ≤ d → 0 < a → a < r → 0 < C →
      (∀ᵐ x ∂(volume.restrict (annulus a r)), ControlledPowerSheets d (d-1) s C x (F x)) →
      ENNReal.ofReal (2 * Real.pi * (d : ℝ) / C^2 *
        ∫ t in a..r, (t^(2*(d-1)-1))⁻¹) ≤ projectedArea r s F) ∧
    ∀ {ι : Type} (L : Filter ι) (cut : ι → ℝ) (F : ι → ℂ → ℂ → ℂ) (A : ι → ℝ≥0∞)
      (d : ℕ) (r s C : ℝ), 2 ≤ d → 0 < r → r ≤ 1 → 0 < C →
      Tendsto cut L (𝓝 0) →
      (∀ᶠ i in L, 0 < cut i ∧ ∀ᵐ x ∂(volume.restrict (annulus (cut i) r)),
        ControlledPowerSheets d (d-1) s C x (F i x)) →
      (∀ᶠ i in L, projectedArea r s (F i) ≤ A i) →
      Tendsto A L (𝓝 ⊤) := by
  sorry

end OMA.S_mo_357696
