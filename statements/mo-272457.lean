import Mathlib

/-!
# KL Divergence - Convolution of distributions

Source: https://mathoverflow.net/questions/272457

No strict uniform improvement in terms of the input divergence and a
bounded integer-valued noise law is possible. For any two input laws,
space their integer labels by more than the noise range. Convolution
then preserves their original divergence, since one can recover the
input from the noisy output.
-/

namespace OMA.S_mo_272457

open MeasureTheory InformationTheory

theorem main :
    ∀ (P Q N : Measure ℤ)
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure N]
      (d : ℤ), 0 < d → (∀ᵐ y ∂N, 0 ≤ y ∧ y < d) →
      klDiv ((P.map (fun x => x * d)).conv N) ((Q.map (fun x => x * d)).conv N) =
        klDiv P Q := by
  sorry

end OMA.S_mo_272457
