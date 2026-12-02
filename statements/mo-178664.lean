import Mathlib

/-!
# Stability of convergence in distribution under randomization

Source: https://mathoverflow.net/questions/178664
Credit: @jaredwilder

The asker (EDIT): take `X^n_t = X_t` for all `n ≥ 1`, with `X` non-negative with continuous paths,
and `Y` likewise, the integrals over `ℝ` finite. If `∫_{-x}^x X_t dt → ∫_{-x}^x Y_t dt` in
distribution for every `x > 0`, does the same convergence hold with `x` replaced by `∞`?
For a sequence constant in `n`, convergence in distribution to the law of `∫_{-x}^x Y` says
exactly that the two laws are equal. Answer proved here: yes.

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- The EDIT case is stated (the sequence is constant in `n`), the sharp case the asker still asks about.
- Convergence in distribution of a constant sequence is written as equality of laws (`Measure.map`).
- Processes are jointly measurable maps `ℝ × Ω → ℝ`, non-negative, with continuous paths.
- Finite integral over `ℝ` is pathwise integrability; the support condition on `[m, M]` is not needed and dropped.
-/

namespace OMA.S_mo_178664

open MeasureTheory

theorem main :
    ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)] (X Y : ℝ → Ω → ℝ),
      Measurable (Function.uncurry X) → Measurable (Function.uncurry Y) →
      (∀ t ω, 0 ≤ X t ω) → (∀ t ω, 0 ≤ Y t ω) →
      (∀ ω, Continuous fun t => X t ω) → (∀ ω, Continuous fun t => Y t ω) →
      (∀ ω, Integrable fun t => X t ω) → (∀ ω, Integrable fun t => Y t ω) →
      (∀ x : ℝ, 0 < x →
        Measure.map (fun ω => ∫ t in -x..x, X t ω) volume =
          Measure.map (fun ω => ∫ t in -x..x, Y t ω) volume) →
      Measure.map (fun ω => ∫ t, X t ω) volume = Measure.map (fun ω => ∫ t, Y t ω) volume := by
  sorry

end OMA.S_mo_178664
