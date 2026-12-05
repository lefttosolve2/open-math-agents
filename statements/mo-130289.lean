import Mathlib

/-!
Source: https://mathoverflow.net/questions/130289
Credit: @sturdy4days

The question describes strict decision-theoretic improvement of Simpson's
rule, uniformly over laws on functions. On arbitrary strictly increasing
nodes we use composite three-point Simpson quadrature: on each consecutive
pair of subintervals integrate the quadratic interpolant. On a uniform grid
this is the usual composite Simpson formula.

Continuous paths suffice to represent the unrestricted joint laws of the
samples and the integral. For any prescribed data use the interpolation
polynomial, then add a multiple of the product of the squares of the node
differences to set the integral independently. This lift is linear and
continuous in the data and prescribed integral. The expectations below are
compared whenever both are finite.
-/

namespace OMA.S_mo_130289
open MeasureTheory
open scoped unitInterval Interval

abbrev Path := C(unitInterval, ℝ)

/-- Use Borel laws for the uniform topology on continuous paths. -/
def pathEvents : MeasurableSpace Path := borel Path
local instance : MeasurableSpace Path := pathEvents
abbrev Data (m : ℕ) := Fin (2*m+1) → ℝ

/-- Integrate the quadratic interpolating the three samples. -/
noncomputable def panel (a b c u v w : ℝ) : ℝ :=
  ∫ z in a..c, u*((z-b)*(z-c))/((a-b)*(a-c)) +
    v*((z-a)*(z-c))/((b-a)*(b-c)) + w*((z-a)*(z-b))/((c-a)*(c-b))

noncomputable def simpson {m : ℕ} (x : Fin (2*m+1) → unitInterval) (y : Data m) : ℝ :=
  ∑ i : Fin m,
    let j : Fin (2*m+1) := ⟨2*i.val, by omega⟩
    let k : Fin (2*m+1) := ⟨2*i.val+1, by omega⟩
    let l : Fin (2*m+1) := ⟨2*i.val+2, by omega⟩
    panel (x j) (x k) (x l) (y j) (y k) (y l)

/-- The loss for the node observations of one path. -/
noncomputable def incurred {m : ℕ} (x : Fin (2*m+1) → unitInterval)
    (L : ℝ → ℝ) (estimate : Data m → ℝ) (f : Path) : ℝ :=
  L ((∫ t : unitInterval, f t) - estimate (fun i => f (x i)))

/-- The literal assertion of strict uniform risk improvement stated in the
question, with the convex loss fixed before the competing rule is chosen. -/
theorem main : ∀ (m : ℕ), 0 < m → ∀ x : Fin (2*m+1) → unitInterval,
    StrictMono x → x 0 = 0 → x (Fin.last (2*m)) = 1 →
    ∀ L : ℝ → ℝ, ConvexOn ℝ Set.univ L →
    ∃ g : Data m → ℝ, Measurable g ∧
      (∀ μ : Measure Path, IsProbabilityMeasure μ →
        Integrable (incurred x L g) μ → Integrable (incurred x L (simpson x)) μ →
        ∫ f, incurred x L g f ∂μ ≤ ∫ f, incurred x L (simpson x) f ∂μ) ∧
      (∃ μ : Measure Path, IsProbabilityMeasure μ ∧
        Integrable (incurred x L g) μ ∧ Integrable (incurred x L (simpson x)) μ ∧
        ∫ f, incurred x L g f ∂μ < ∫ f, incurred x L (simpson x) f ∂μ) := by
  sorry

end OMA.S_mo_130289
