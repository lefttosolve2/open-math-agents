import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The union of an exhaustion does not determine Sobolev density

Source: https://mathoverflow.net/questions/181816
Credit: @thatoneguy006

On the flat circle of circumference one, two increasing families of open
sets have the same union of full measure. Every Sobolev function belongs
to the space supported almost everywhere in the punctured circle (the
constant family), but the spaces for the expanding arcs cannot approximate
the constant function 1. This answers the question of whether the union
alone guarantees density, even in the open case.

The interval model identifies 0 and 1. We use absolutely continuous
representatives with square-integrable derivative and equal endpoint
values, the usual one-dimensional description of the periodic Sobolev
space. Compact support in the ambient circle is automatic.
-/

open MeasureTheory Set

namespace OMA.S_mo_181816

structure CircleH1 where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  continuousValue : ContinuousOn value (Icc 0 1)
  periodicBoundary : value 0 = value 1
  integrableSlope : IntervalIntegrable slope volume 0 1
  integrableSlopeSq : IntervalIntegrable (fun x => slope x ^ 2) volume 0 1
  primitive : ∀ x ∈ Icc (0 : ℝ) 1, value x - value 0 = ∫ t in 0..x, slope t

def punctured : Set ℝ := Ioo 0 1

def arc (n : ℕ) : Set ℝ :=
  Ioo (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))

def CircleH1.SupportedAE (u : CircleH1) (s : Set ℝ) : Prop :=
  u.value =ᵐ[volume.restrict (Icc (0 : ℝ) 1 \ s)] fun _ => 0

noncomputable def CircleH1.sqDistOne (u : CircleH1) : ℝ :=
  (∫ x in (0 : ℝ)..1, (u.value x - 1) ^ 2) + (∫ x in (0 : ℝ)..1, u.slope x ^ 2)

theorem main :
    Monotone arc ∧ (∀ n, IsOpen (arc n)) ∧ (⋃ n, arc n) = punctured ∧
      volume (Icc (0 : ℝ) 1 \ punctured) = 0 ∧
      (∀ u : CircleH1, u.SupportedAE punctured) ∧
      (∃ u : CircleH1, u.value = (fun _ => 1) ∧ u.sqDistOne = 0) ∧
      (∀ (u : CircleH1) (n : ℕ), u.SupportedAE (arc n) → 1 / 2 ≤ u.sqDistOne) := by
  sorry

end OMA.S_mo_181816
