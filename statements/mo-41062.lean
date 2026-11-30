import Mathlib

/-!
# Topological obstruction to inflating every ball

MathOverflow 41062, Inflating/Deflating diffeomorphism, answer by rpotrie.
https://mathoverflow.net/a/41145

A nontransitive homeomorphism has a positive-radius ball whose integer
iterates all miss the same nonempty open set. A finite volume that is
positive on open sets therefore bounds all those volumes strictly
below the total volume. These hypotheses include smooth volume on a
compact Riemannian manifold.
-/

open Set MeasureTheory

namespace OMA.S_mo_41062

theorem main :
    ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (f : X ≃ₜ X),
      (¬ ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℤ, ((fun y => (f ^ n) y) '' U ∩ V).Nonempty) →
      ∃ (x : X) (r : ℝ) (V : Set X), 0 < r ∧ IsOpen V ∧ V.Nonempty ∧
        μ Vᶜ < μ univ ∧
          ∀ n : ℤ, μ ((fun y => (f ^ n) y) '' Metric.ball x r) ≤ μ Vᶜ := by
  sorry

end OMA.S_mo_41062
