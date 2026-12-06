import Mathlib

/-!
# Two critical times for the planar heat flow

The question asks whether every zero of a heat-flow functional is a crossing
from negative to positive. Smooth compactly supported data satisfying the given
two moment conditions can have two distinct positive zeros. They lie on opposite
sides of time one.

For general admissible data of mass M the functional is asymptotic to
3 M²/(16 π t²) when M is positive. For a prescribed observation function,
the theorem also gives a sufficient condition on the initial profile for a zero
after time one. The condition uses only spatial integrals of the two given
functions. Here the plane has the usual product Lebesgue measure, and square
is squared Euclidean length.

Original question https://mathoverflow.net/questions/223745/properties-of-the-solution-of-the-heat-equation
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Function

namespace OMA.S_mo_223745

abbrev Plane := ℝ × ℝ

def profile (s : ℝ) := (1-s)*exp (-s)

def square (x : Plane) := x.1^2+x.2^2

def heatK (t : ℝ) (x : Plane) := (4*π*t)⁻¹ * exp (-(square x)/(4*t))

def temperature (u : Plane → ℝ) (t : ℝ) (x : Plane) := ∫ y, u y * heatK t (x-y)

def diagnostic (u a : Plane → ℝ) (t : ℝ) :=
  (∫ x, (temperature u t x - u x) * deriv (fun s ↦ temperature u s x) t) -
   ∫ x, a x * deriv (fun s ↦ temperature u s x) t

def spatialAverage (u : Plane → ℝ) (x : Plane) :=
  ∫ y, u y * profile (square (x-y)/4)

def spatialTest (u a : Plane → ℝ) : Prop :=
  (∫ x, u x * spatialAverage u x) + (∫ x, a x * spatialAverage u x) <
    -(∫ x, u x)^2 / 4

theorem main :
    (∃ u a : Plane → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ (∀ x, 0 ≤ u x) ∧
      ContDiff ℝ (⊤ : ℕ∞) a ∧ HasCompactSupport a ∧ (∫ x, a x) = 0 ∧
      (0 < ∫ x, (a x)^2) ∧ (∫ x, a x * u x) = (∫ x, (a x)^2) ∧
      ∃ t₁ ∈ Ioo (1/16:ℝ) 1, ∃ t₂ ∈ Ioo (1:ℝ) 16,
        diagnostic u a t₁ = 0 ∧ diagnostic u a t₂ = 0) ∧
    (∀ u a : Plane → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u → (∀ x, 0 ≤ u x) →
      ContDiff ℝ (⊤ : ℕ∞) a → HasCompactSupport a → (∫ x, a x) = 0 →
        Tendsto (fun t ↦ 4*π*t^2*diagnostic u a t) atTop (𝓝 (3/4*(∫ x, u x)^2)) ∧
        Tendsto (diagnostic u a) atTop (𝓝 0) ∧
        (0 < ∫ x, u x → spatialTest u a → ∃ t > 1, diagnostic u a t = 0)) := by
  sorry

end OMA.S_mo_223745
