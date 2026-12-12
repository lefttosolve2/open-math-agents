import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Can the essential modulus detect bounded variation?

Source: https://mathoverflow.net/questions/331926
Credit: James Baxter (question), @siddsg7 (argument and formalization).
Related statement proposal: https://github.com/lefttosolve2/open-math-agents/pull/159028

We use global BV on ℝⁿ, the space of integrable functions with finite
distributional variation. We use scalar compactly supported C¹ test
functions for each coordinate derivative. This is equivalent to testing
divergences of unit-bounded vector fields, by using one component at
a time in one direction and summing the n estimates in the other.

The source asks for a subset of the range of M that detects BV among
*all* measurable functions. A subset of the whole codomain gives the
same question, by intersection with the range. We take real-valued
representatives, Euclidean balls and a.e. bounds on these balls, which
allow discarding a null set as in the question. An unbounded set of
admissible radii gives the extended value ∞.

In fact every modulus attained by a BV function is also attained by a
function outside BV, even if the observer sees the modulus pointwise.
This obstruction uses the global integrability requirement. It is
distinct from the question of detecting finite variation among L¹ inputs.
-/

namespace OMA.S_mo_331926
open MeasureTheory Set
open scoped ENNReal
noncomputable section

abbrev Point (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

def radius (f : Point n → ℝ) (x : Point n) (ε : Set.Ioi (0 : ℝ)) : ℝ≥0∞ :=
  sSup {r | ∃ d : ℝ, 0 ≤ d ∧ r = ENNReal.ofReal d ∧
    ∀ᵐ y ∂(volume : Measure (Point n)),
      (∑ i, (y i - x i)^2) < d^2 → |f y - f x| ≤ ε.val}

def BV (f : Point n → ℝ) : Prop :=
  Integrable f ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ i : Fin n, ∀ φ : Point n → ℝ,
    ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ x, |φ x| ≤ 1) →
      |∫ x, f x * fderiv ℝ φ x (Pi.single i 1)| ≤ K

def Claim : Prop := ∀ n : ℕ, 0 < n →
    (∀ f : Point n → ℝ, Measurable f → BV f →
      ∃ g : Point n → ℝ, Measurable g ∧ ¬ BV g ∧ radius g = radius f) ∧
    ¬ ∃ V : Set (Point n → Set.Ioi (0 : ℝ) → ℝ≥0∞),
      ∀ f : Point n → ℝ, Measurable f → (BV f ↔ radius f ∈ V)

end

theorem main : Claim := by
  sorry

end OMA.S_mo_331926
