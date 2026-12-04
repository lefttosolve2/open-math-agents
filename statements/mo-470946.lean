import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Strengthening the Kovner-Besicovich theorem for centrally symmetric hexagons

Source: https://mathoverflow.net/questions/470946
Credit: @gawydion

The Kovner-Besicovich theorem states that every convex set `S ⊆ ℝ²` contains a centrally
symmetric subset of area at least `2/3` of the area of `S`. The question asks whether every
unit-area convex set `S ⊆ ℝ²` contains a centrally symmetric hexagon of area at least `2/3`.

Conventions:
* A centrally symmetric hexagon with center `c` and half-diagonals `v₀, v₁, v₂ ∈ ℝ²` is
  represented as the convex hull of the six points `{c ± v₀, c ± v₁, c ± v₂}`.
* Area is measured by 2-dimensional Lebesgue measure `MeasureTheory.volume` on `Fin 2 → ℝ`.
-/

namespace OMA.S_mo_470946

/-- The convex hull of six points centrally symmetric about `c` with offsets `v : Fin 3 → (Fin 2 → ℝ)`. -/
def symmHexagon (c : Fin 2 → ℝ) (v : Fin 3 → (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) :=
  convexHull ℝ (Set.range (fun i => c + v i) ∪ Set.range (fun i => c - v i))

theorem main :
    ∀ S : Set (Fin 2 → ℝ),
      Convex ℝ S →
      MeasureTheory.volume S = 1 →
      ∃ (c : Fin 2 → ℝ) (v : Fin 3 → (Fin 2 → ℝ)),
        symmHexagon c v ⊆ S ∧
        (2 : ENNReal) / 3 ≤ MeasureTheory.volume (symmHexagon c v) := by
  sorry

end OMA.S_mo_470946
