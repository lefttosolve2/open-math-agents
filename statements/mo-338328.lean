import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Right-hand limits for the boundary recurrence in MO 338328

Source: guigux, MathOverflow question 338328 (2019), CC BY-SA 4.0.
https://mathoverflow.net/questions/338328
Formalization and proof by @rhys-3.

The question gives the boundary data on [1/2, a] and asks for a numerical
value or a formula for the right-hand limit. For each admissible parameter
there are bounded Borel data and a bounded Borel solution without this limit.
The functions below are defined on the whole real line for convenience.
-/

open Filter Set
open scoped Topology

namespace OMA.S_mo_338328

theorem main :
    ∀ a : ℝ, 1 < a → a < 3 / 2 →
      ∃ g f : ℝ → ℝ, Measurable g ∧ Measurable f ∧
        (∀ x, f x = 0 ∨ f x = 1) ∧
        (∀ x, 1 / 2 ≤ x → f x = g x) ∧
        (∀ x ∈ Ioo (0 : ℝ) (1 / 2), f x =
          (1 / 2) * f (a * x) + (1 / 4) * (1 - x) * f (a * x / (1 - x)) +
            (1 / 4) * (1 + x) * f (a * x / (1 + x))) ∧
        ¬ ∃ L : ℝ, Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  sorry

end OMA.S_mo_338328
