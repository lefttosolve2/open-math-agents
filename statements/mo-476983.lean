import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Besov spaces containing piecewise linear functions

Source: https://mathoverflow.net/questions/476983

A piecewise linear function is a continuous function given pointwise by one of finitely
many affine maps. This describes the usual finite polyhedral piecewise affine functions:
the equality hyperplanes of the affine maps subdivide the ambient space into cells, and
on each cell continuity forces a single affine value.

Besov membership uses the inhomogeneous finite-difference norm with a dyadically sampled
modulus of smoothness of order strictly greater than the smoothness parameter. Domain
membership means equality almost everywhere on the domain with an ambient Besov function.
Lebesgue measure and the maximum norm are used on the coordinate model of Euclidean space.
The open set is bounded, nonempty and regular open, meaning it equals the interior of its
closure. The statement gives the full range for every such set in every positive dimension.
The reciprocal of the infinite exponent is zero.
-/

namespace OMA.S_mo_476983

open MeasureTheory Set
open scoped ENNReal

abbrev Space (d : ℕ) := Fin d → ℝ

def PiecewiseAffine {d : ℕ} (f : Space d → ℝ) : Prop :=
  Continuous f ∧ ∃ pieces : Finset (Space d →ᵃ[ℝ] ℝ),
    ∀ x, ∃ a ∈ pieces, f x = a x

noncomputable def dyadic (j : ℕ) : ℝ := (1 / 2) ^ j

noncomputable def scaleValue {d : ℕ} (p : ℝ≥0∞) (s : ℝ) (f : Space d → ℝ) (j : ℕ) :
    ℝ≥0∞ :=
  ENNReal.ofReal (dyadic j) ^ (-s) *
    ⨆ h : {h : Space d // ‖h‖ ≤ dyadic j},
      eLpNorm ((fwdDiff h.1)^[⌊s⌋₊ + 2] f) p volume

def Besov {d : ℕ} (p q : ℝ≥0∞) (s : ℝ) (f : Space d → ℝ) : Prop :=
  MemLp f p volume ∧
    if q = ∞ then (⨆ j, scaleValue p s f j) < ∞
    else (∑' j, scaleValue p s f j ^ q.toReal) < ∞

def BesovOn {d : ℕ} (Ω : Set (Space d)) (p q : ℝ≥0∞) (s : ℝ) (f : Space d → ℝ) : Prop :=
  ∃ g, Besov p q s g ∧ g =ᵐ[volume.restrict Ω] f

theorem main : ∀ (d : ℕ), 0 < d → ∀ (Ω : Set (Space d)),
    IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω → interior (closure Ω) = Ω →
    ∀ (p q : ℝ≥0∞) (s : ℝ), 1 ≤ p → 1 ≤ q → 0 < s →
    ((∀ f, PiecewiseAffine f → BesovOn Ω p q s f) ↔
      s < 1 + 1 / p.toReal ∨ (s = 1 + 1 / p.toReal ∧ q = ∞)) := by
  sorry

end OMA.S_mo_476983
