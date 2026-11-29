import Mathlib

/-!
# Is `π⁻² ∫₀^{πt} arccos(sin s / (1 + 2 sin s)) ds` irrational for some rational `t`?

Source: https://mathoverflow.net/questions/129710
Credit: @ymontenegro

Question (MathOverflow 129710, 2013): "Does there exist any rational t, such that |t|<1/10 and the
integral (1/π²) ∫_0^{πt} arccos(sin s/(1+2 sin s)) ds is irrational?" The integral comes from
arXiv:1304.7464. The question has no answers, and the comments describe it as difficult.

Formalization notes:
- `main` states the affirmative answer: such a rational `t` exists.
- For `|s| < π/10` we have `1 + 2 sin s > 0` and `|sin s / (1 + 2 sin s)| ≤ 1`. The integrand is
  therefore continuous on the whole interval, and `Real.arccos` is the usual principal value
  there. For `t < 0` the oriented interval integral `∫ s in 0..πt` is the source's `∫_0^{πt}`.
-/

namespace OMA.S_mo_129710

open Real

theorem main : ∃ t : ℚ, |t| < 1 / 10 ∧
    Irrational ((1 / π ^ 2) * ∫ s in (0 : ℝ)..(π * (t : ℝ)), arccos (sin s / (1 + 2 * sin s))) := by
  sorry

end OMA.S_mo_129710
