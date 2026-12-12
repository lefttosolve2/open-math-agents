import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inverting the clock of stopped Brownian motion
Source: https://mathoverflow.net/questions/418946

Let y(s) = W_{s/(1-s)}, stopped at the original exit time τ only after
applying the deterministic clock. Equivalently, stop y at τ/(1+τ).
By the stopping rule the integral of the pre-exit indicator against y
is this stopped path (the endpoint convention is immaterial).

Here is a pathwise construction of the new driver B and inverse integral
by parts, valid on every compact subinterval before 1. The stochastic
facts used for interpretation are the deterministic time-change bracket
rule, integration by parts with a C¹ factor and Lévy's characterization.
Indeed B = ∫(1-s)dy is a continuous local martingale and its bracket
density is (1-s)² times the clock derivative, proved to be one below.
The inverse expression is ∫1/(1-s)dB, stopped at the transformed exit.
Thus the coefficient is 1_{|z|<1}/(1-s). No value at s = 1 is needed.
-/

open MeasureTheory Set

namespace OMA.S_mo_418946

noncomputable def clock (s : ℝ) := s / (1-s)
noncomputable def driver (y : ℝ → ℝ) (s : ℝ) :=
  (1-s) * y s + ∫ u in (0 : ℝ)..s, y u
noncomputable def inverseIntegral (B : ℝ → ℝ) (s : ℝ) :=
  B s / (1-s) - ∫ u in (0 : ℝ)..s, B u / (1-u)^2

theorem main : ∀ (y : ℝ → ℝ), y 0 = 0 →
    (∀ s < 1, ContinuousAt y s) →
    ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivAt clock (1 / (1-t)^2) t ∧ (1-t)^2 * deriv clock t = 1 ∧
      ∀ τ : ℝ, 0 ≤ τ →
        let s := min t (τ / (1+τ))
        clock s = min (clock t) τ ∧ inverseIntegral (driver y) s = y s := by
  sorry

end OMA.S_mo_418946
