import Mathlib

/-!
# Characterising functions of bounded variation by their modulus of continuity

Source: https://mathoverflow.net/questions/331926
Credit: @marcusbuffett

Use the global space BV, defined by integrability and finite distributional
variation. The modulus records the supremum of radii on which the given
oscillation bound holds almost everywhere. An extended nonnegative radius
allows the supremum to be infinite. In every positive dimension there is no
set of moduli that characterizes global BV.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace OMA.S_mo_331926

abbrev Space (n : ℕ) := Fin n → ℝ

noncomputable def modulus {n : ℕ} (f : Space n → ℝ) (x : Space n) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ≥0) (_ : ∀ᵐ y ∂volume.restrict {y | ∑ i, (y i - x i) ^ 2 < (r : ℝ) ^ 2}, |f y - f x| ≤ ε), (r : ℝ≥0∞)

noncomputable def divergence {n : ℕ} (φ : Space n → Space n) (x : Space n) : ℝ :=
  ∑ i, fderiv ℝ (fun y ↦ φ y i) x (Pi.single i 1)

def GlobalBV {n : ℕ} (f : Space n → ℝ) : Prop :=
  Integrable f ∧ ∃ C : ℝ, ∀ φ : Space n → Space n,
    ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ x, ∀ i, |φ x i| ≤ 1) →
      |∫ x, f x * divergence φ x| ≤ C

theorem main : ∀ (n : ℕ), 0 < n →
    ¬ ∃ V : Set (Space n → ℝ → ℝ≥0∞), ∀ f : Space n → ℝ, Measurable f →
      (GlobalBV f ↔ modulus f ∈ V) := by
  sorry

end OMA.S_mo_331926
