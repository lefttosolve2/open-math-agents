import Mathlib

/-! The Hausdorff formula applied to edist raised to a positive power returns
the same power of the original Hausdorff edistance, even on arbitrary subsets.
For exponent two the resulting distance can fail the triangle inequality.

Source: https://mathoverflow.net/questions/393133
-/

namespace OMA.S_mo_393133

open Set Metric
open scoped ENNReal

noncomputable def powered {X : Type} [PseudoEMetricSpace X]
    (a : ℝ) (A B : Set X) : ℝ≥0∞ :=
  (⨆ x ∈ A, ⨅ y ∈ B, (edist x y) ^ a) ⊔ (⨆ y ∈ B, ⨅ x ∈ A, (edist y x) ^ a)

theorem main :
    (∀ (X : Type) [PseudoEMetricSpace X] (a : ℝ), 0 < a → ∀ A B : Set X,
      powered a A B = (hausdorffEDist A B) ^ a) ∧
    powered 2 ({0} : Set ℝ) {2} >
      powered 2 ({0} : Set ℝ) {1} + powered 2 ({1} : Set ℝ) {2} := by sorry

end OMA.S_mo_393133
