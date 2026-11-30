import Mathlib

/-!
# A subset of plane that meets every line at length one

Source: https://mathoverflow.net/questions/261267
Credit: @ssepic

The question: "Is there a subset of plane whose intersection with every line has length one?"
The post adds that such a set is easy to construct under the continuum hypothesis, and that no
such set is Lebesgue measurable (Kolountzakis–Papadimitrakis, Theorem 7); the question is
whether one exists outright (in ZFC, without CH).

Formalization notes:
* The plane is `EuclideanSpace ℝ (Fin 2)`. Every line is `{p + t • v | t : ℝ}` for a point `p`
  and a unit vector `v`, and `t ↦ p + t • v` is an isometry of `ℝ` onto the line, so the length
  (1-dimensional Lebesgue measure) of `S ∩ line` is the Lebesgue measure of
  `{t : ℝ | p + t • v ∈ S}`. Every parametrization of the same line gives the same value.
* "Has length one" is read as: this set of parameters is Lebesgue measurable and has measure
  `1`.
* The set `S` itself is not required to be measurable (by the cited theorem it cannot be).
-/

namespace OMA.S_mo_261267

open MeasureTheory

/-- There is a set `S` in the plane meeting every line in a set of length exactly `1`. -/
theorem main :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
      ∀ p v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 →
        MeasurableSet {t : ℝ | p + t • v ∈ S} ∧ volume {t : ℝ | p + t • v ∈ S} = 1 := by
  sorry

end OMA.S_mo_261267
