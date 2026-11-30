import OMAReductions.R_mo_297054_R1_H1_R1

-- Reduction mo-297054.R1.H1.R1.H2.R1 of step mo-297054.R1.H1.R1.H2
-- Credit: @Oceanswave

/-!
# Phase-Normalized Division-Free Reduction of Krzyż's Conjecture for `n = 5` (`mo-297054`)

Eliminates complex norm, `Nat.factorial 5`, and division from `OMA.R_mo_297054_R1_H1_R1.H2`:
rotating `f` by a unimodular constant `c = ‖a‖ / a` normalizes `iteratedDeriv 5 f 0` to be real
and nonnegative without changing nonvanishing or `‖f z‖ ≤ 1`, reducing the `n = 5` bound
equivalently to `Real.exp 1 * (iteratedDeriv 5 f 0).re ≤ 240`.
-/

namespace OMA.R_mo_297054_R1_H1_R1_H2_R1

def H1 : Prop :=
  (∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1) →
    (iteratedDeriv 5 f 0).im = 0 → 0 ≤ (iteratedDeriv 5 f 0).re →
    Real.exp 1 * (iteratedDeriv 5 f 0).re ≤ 240) →
  (∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1) →
    ‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖ ≤ 2 / Real.exp 1)

def H2 : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1) →
    (iteratedDeriv 5 f 0).im = 0 → 0 ≤ (iteratedDeriv 5 f 0).re →
    Real.exp 1 * (iteratedDeriv 5 f 0).re ≤ 240

theorem main : H1 → H2 → OMA.R_mo_297054_R1_H1_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_mo_297054_R1_H1_R1_H2_R1
