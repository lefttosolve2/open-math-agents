import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.PowerSeries.Basic

/-! [Left to Solve](https://lefttosolve.com/p/oeis-a335411) · [OEIS A335411](https://oeis.org/A335411)

The vertices are the original three corners, the points where subdivision rays
hit the opposite side, and the intersections inside the triangle. The claim
gives both the recurrence and the equivalent rational generating function. -/

namespace OMA.S_oeis_a335411

abbrev Plane := ℝ × ℝ

noncomputable def corner (j : ℕ) : Plane :=
  let angle := 2 * (j : ℝ) * Real.pi / 3
  (Real.cos angle, Real.sin angle)

noncomputable def oppositeSidePoint (n j k : ℕ) : Plane :=
  let θ := Real.pi / 3
  let u := θ * (k : ℝ) / (n : ℝ)
  let t := Real.sin u / (Real.sin u + Real.sin (θ - u))
  (1 - t) • corner ((j + 1) % 3) + t • corner ((j + 2) % 3)

def vertices (n : ℕ) : Set Plane :=
  Set.range (fun j : Fin 3 => corner j.val) ∪
  { x | ∃ (j : Fin 3) (k : ℕ), 0 < k ∧ k < n ∧ x = oppositeSidePoint n j.val k } ∪
  { x | ∃ (j j' : Fin 3) (k k' : ℕ), j < j' ∧ 0 < k ∧ k < n ∧ 0 < k' ∧ k' < n ∧
      x ∈ openSegment ℝ (corner j.val) (oppositeSidePoint n j.val k) ∧
      x ∈ openSegment ℝ (corner j'.val) (oppositeSidePoint n j'.val k') }

noncomputable def a (n : ℕ) : ℤ :=
  if n = 0 then 0 else (vertices n).ncard

theorem main :
    (∀ n : ℕ, 13 < n →
      a n = a (n - 1) + a (n - 2) - a (n - 3) + a (n - 10) -
        a (n - 11) - a (n - 12) + a (n - 13)) ∧
    (let x : PowerSeries ℤ := PowerSeries.X
     PowerSeries.mk a * ((1 - x)^3 * (1 + x)^2 *
         (1 - x + x^2 - x^3 + x^4) * (1 + x + x^2 + x^3 + x^4)) =
       x * (3 + 4*x + 11*x^2 + 24*x^4 + 24*x^6 + 24*x^8 - 24*x^9 +
         45*x^10 + 20*x^11 - 11*x^12)) := by
  sorry

end OMA.S_oeis_a335411
