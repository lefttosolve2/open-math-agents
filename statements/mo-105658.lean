import Mathlib

/-!
# Generalization of the non-existence of a monostatic planar body

Source: https://mathoverflow.net/questions/105658
Credit: @King-ty

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_105658

open MeasureTheory

noncomputable section

/-- Rotation of the plane through angle `θ`. -/
def rotate (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2,
    Real.sin θ * p.1 + Real.cos θ * p.2)

/-- The congruent body obtained by rotating by `θ` and then translating by `x`. -/
def displaced (K : Set (ℝ × ℝ)) (x : ℝ × ℝ) (θ : ℝ) : Set (ℝ × ℝ) :=
  (fun p => x + rotate θ p) '' K

/-- The minimum over translations of the negative measure of the displaced body. -/
def minPotential (μ : Measure (ℝ × ℝ)) (K : Set (ℝ × ℝ)) (θ : ℝ) : ℝ :=
  sInf (Set.range (fun x : ℝ × ℝ => -(μ (displaced K x θ)).toReal))

/-- A finite Borel measure with a nonnegative log-concave density.  Here
`f (t • x + (1 - t) • y) ≥ f x ^ t * f y ^ (1 - t)` uses real powers. -/
def IsLogConcaveMeasure (μ : Measure (ℝ × ℝ)) : Prop :=
  ∃ f : ℝ × ℝ → ℝ, Integrable f volume ∧ (∀ x, 0 ≤ f x) ∧
        (∀ x y : ℝ × ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      f x ^ t * f y ^ (1 - t) ≤ f (t • x + (1 - t) • y)) ∧
    μ = volume.withDensity (fun x => ENNReal.ofReal (f x))

/-- The conjecture stated explicitly after Problems 1 and 2 in the source:
if the minimum potential is monotone on the two indicated arcs, it is constant. -/
theorem main :
    ∀ (μ : Measure (ℝ × ℝ)) (K : Set (ℝ × ℝ)),
      IsLogConcaveMeasure μ → Convex ℝ K → IsCompact K → K.Nonempty →
      ∀ θ₁ θ₂ : ℝ, θ₁ ≤ θ₂ → θ₂ ≤ θ₁ + 2 * Real.pi →
      MonotoneOn (minPotential μ K) (Set.Icc θ₁ θ₂) →
      AntitoneOn (minPotential μ K) (Set.Icc θ₂ (θ₁ + 2 * Real.pi)) →
      ∀ θ : ℝ, minPotential μ K θ = minPotential μ K θ₁ := by
  sorry

end

end OMA.S_mo_105658

