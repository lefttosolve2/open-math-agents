import Mathlib

/-!
# The constant-one estimate for a mean-subtracted field

https://mathoverflow.net/questions/106881

The mean is the best constant approximation in L². The squared error at
any constant is the squared error at the mean plus the corresponding
constant-field error. The resulting constant-one graph-norm estimate
applies in particular when the auxiliary field is the weak curl.
-/

open MeasureTheory

namespace OMA.S_mo_106881

noncomputable def energy {X E : Type*} [MeasurableSpace X] [Norm E]
    (μ : Measure X) (f : X → E) : ℝ :=
  ∫ x, ‖f x‖ ^ 2 ∂μ

theorem main :
    ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : 0 < μ.real Set.univ) (f : X → E), MemLp f 2 μ →
    let mean := (μ.real Set.univ)⁻¹ • ∫ x, f x ∂μ
    (∀ c : E, energy μ (fun x => f x - c) =
      energy μ (fun x => f x - mean) + μ.real Set.univ * ‖mean - c‖ ^ 2) ∧
    (∀ v : X → E, MemLp v 2 μ →
      Real.sqrt (energy μ (fun x => f x - mean)) ≤
        Real.sqrt (energy μ f + energy μ v)) := by
  sorry

end OMA.S_mo_106881
