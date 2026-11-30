import Mathlib

/-!
# Analytic families with Morse endpoints

Source: https://mathoverflow.net/questions/373572
Credit: @marcusbuffett

An affirmative answer would exclude the following counterexample on the compact
analytic circle. A periodic analytic lift is described in the angular chart,
where the second derivative detects nondegeneracy at each critical point.
-/

namespace OMA.S_mo_373572

open MeasureTheory

def IsMorse (f : ℝ → ℝ) : Prop :=
  ∀ x, deriv f x = 0 → deriv (deriv f) x ≠ 0

theorem main :
    ∃ f : ℝ → ℝ → ℝ,
      AnalyticOnNhd ℝ (fun p : ℝ × ℝ => f p.1 p.2) Set.univ ∧
      (∀ t, Function.Periodic (f t) (2 * Real.pi)) ∧
      IsMorse (f 0) ∧ IsMorse (f 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ (∀ x y, f t x = f t y)) ∧
      volume {t ∈ Set.Icc (0 : ℝ) 1 | ¬ IsMorse (f t)} ≠ 0 := by sorry

end OMA.S_mo_373572
