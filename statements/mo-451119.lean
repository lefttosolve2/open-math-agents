import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Compound Poisson interpretation of the Lévy jump factor
Source: https://mathoverflow.net/questions/451119

We work at the level of characteristic functions as in the question.
u is a real linear frequency on the state space. For finite ν with mass
λ > 0 the mark law is ν/λ. Conditional on n jumps its characteristic
function is (∫ χ dν / λ)^n by independence. Multiplying by the Poisson
weight exp(-λt)(λt)^n/n! cancels λ^n, giving exactly the summand below.
The formula also covers λ = 0. No jump size outside the support needs
to be available, and no family of clocks at individual points is needed.

For possibly infinite ν the Lévy condition on large jumps and finite
first moment on small jumps together say ∫ min(‖x‖,1) dν < ∞. We prove
absolute integrability, the compensator shift into the drift, finiteness
of every cutoff intensity and convergence of the compound Poisson
characteristic functions as the cutoff goes to zero. This last result is
a limit in law via Lévy continuity, not a finite clock for infinite ν.
The Gaussian and deterministic factors multiply separately throughout.
-/

open Filter MeasureTheory Set Complex
open scoped Topology ENNReal

namespace OMA.S_mo_451119

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

noncomputable def phase (u : E →L[ℝ] ℝ) (x : E) := exp (I * (u x : ℂ))

noncomputable def correction (u : E →L[ℝ] ℝ) (x : E) :=
  if ‖x‖ < 1 then I * (u x : ℂ) else 0

noncomputable def weight (ν : Measure E) (u : E →L[ℝ] ℝ) (t : ℝ) (n : ℕ) :=
  exp (-(t : ℂ) * (ν.real univ : ℂ)) *
    (((t : ℂ) * ∫ x, phase u x ∂ν) ^ n / (n.factorial : ℂ))

noncomputable def jump (ν : Measure E) (u : E →L[ℝ] ℝ) (t : ℝ) :=
  exp ((t : ℂ) * ∫ x, phase u x - 1 ∂ν)

theorem main : ∀ [BorelSpace E] (u : E →L[ℝ] ℝ) (t : ℝ),
    (∀ ν : Measure E, IsFiniteMeasure ν → HasSum (weight ν u t) (jump ν u t)) ∧
    ∀ ν : Measure E, Integrable (fun x => min ‖x‖ 1) ν →
      Integrable (fun x => phase u x - 1) ν ∧ Integrable (correction u) ν ∧
      (∫ x, phase u x - 1 - correction u x ∂ν) =
        (∫ x, phase u x - 1 ∂ν) - (∫ x, correction u x ∂ν) ∧
      (∀ r : ℝ, 0 < r → ν {x | r ≤ ‖x‖} < ∞) ∧
      Tendsto (fun r : ℝ => ∑' n, weight (ν.restrict {x | r ≤ ‖x‖}) u t n)
        (𝓝[>] 0) (𝓝 (jump ν u t)) := by
  sorry

end OMA.S_mo_451119
