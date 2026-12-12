import Mathlib

/-!
# An explicit embedded example of Sobolev nondensity

Source: https://mathoverflow.net/questions/191706
Credit: @treybeathard-jpg

The surface is a complete cylinder of revolution. The period coordinate
is represented by a 2π-periodic function on the covering coordinate plane.
The derivative expressions below are in the orthonormal meridian and
angular frame of the metric dr² + a(r)² dθ².
-/

namespace OMA.S_mo_191706

open Set Filter MeasureTheory Topology
open scoped ENat

abbrev smooth : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)
abbrev CylinderCoordinates := ℝ × ℝ
abbrev UnitCircle := {q : ℝ × ℝ // q.1 ^ 2 + q.2 ^ 2 = 1}

noncomputable def bump (t : ℝ) : ℝ := if 0 < t then Real.exp (-1 / t) else 0

noncomputable def kernel0 (t : ℝ) : ℝ := bump (t - 1 / 4) * bump (3 / 4 - t)

noncomputable def kernel (t : ℝ) : ℝ := kernel0 t / (∫ s, kernel0 s)

noncomputable def width : ℝ :=
  1 + 100 * ((∫ t, |deriv kernel t|) + (∫ t, |deriv (deriv kernel) t|))

/-- The original envelope is extended to negative arguments by its value at zero. -/
noncomputable def scale (H : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t, kernel (t / width) / width / H (max (|r| - t) 0)

noncomputable def phase (b : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..r, (b t)⁻¹

noncomputable def radius (b : ℝ → ℝ) (r : ℝ) : ℝ :=
  b r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r))

noncomputable def height (a : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, Real.sqrt (1 - (deriv a t)^2)

noncomputable def surface (a : ℝ → ℝ) (q : ℝ × UnitCircle) : ℝ × ℝ × ℝ :=
  (a q.1 * q.2.1.1, a q.1 * q.2.1.2, height a q.1)

noncomputable def gaussianCurvature (a : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv (deriv a) r / a r

/-- Smooth tests with compact support in the meridian and full circle variables. -/
def CompactCylinderTest (u : CylinderCoordinates → ℝ) : Prop :=
  ContDiff ℝ smooth u ∧
  (∀ r θ, u (r, θ + 2 * Real.pi) = u (r, θ)) ∧
  ∃ R : ℝ, 0 ≤ R ∧ ∀ r θ, R < |r| → u (r, θ) = 0

noncomputable def dr (u : CylinderCoordinates → ℝ) (q : CylinderCoordinates) : ℝ :=
  fderiv ℝ u q (1, 0)

noncomputable def dtheta (u : CylinderCoordinates → ℝ) (q : CylinderCoordinates) : ℝ :=
  fderiv ℝ u q (0, 1)

noncomputable def angularHessian (a : ℝ → ℝ) (u : CylinderCoordinates → ℝ)
    (q : CylinderCoordinates) : ℝ :=
  dtheta (dtheta u) q / (a q.1)^2 + deriv a q.1 / a q.1 * dr u q

noncomputable def mixedHessian (a : ℝ → ℝ) (u : CylinderCoordinates → ℝ)
    (q : CylinderCoordinates) : ℝ :=
  dr (dtheta u) q / a q.1 - deriv a q.1 / (a q.1)^2 * dtheta u q

/-- Sum of the p-th powers of the orthonormal components, an equivalent Sobolev energy. -/
noncomputable def smoothEnergy (a : ℝ → ℝ) (p : ℝ) (u : CylinderCoordinates → ℝ) : ℝ :=
  ∫ r, ∫ θ in (0 : ℝ)..(2 * Real.pi), a r *
    (|u (r, θ)|^p + |dr u (r, θ)|^p + |dtheta u (r, θ) / a r|^p +
      |dr (dr u) (r, θ)|^p + 2 * |mixedHessian a u (r, θ)|^p +
      |angularHessian a u (r, θ)|^p)

def FiniteRadialEnergy (a : ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  Integrable (fun r => a r * ((f r)^2 + (deriv f r)^2 + (deriv (deriv f) r)^2 +
    (deriv a r / a r * deriv f r)^2))

noncomputable def testPairing (a f : ℝ → ℝ) (u : CylinderCoordinates → ℝ) : ℝ :=
  ∫ r, ∫ θ in (0 : ℝ)..(2 * Real.pi), a r *
    (f r * u (r, θ) + deriv f r * dr u (r, θ) +
      deriv (deriv f) r * dr (dr u) (r, θ) +
      (deriv a r / a r * deriv f r) * angularHessian a u (r, θ))

theorem main :
    ∀ H : ℝ → ℝ, MonotoneOn H (Ici 0) → (∀ r ≥ 0, 1 ≤ H r) →
      IntegrableOn (fun r => (H r)⁻¹) (Ici 0) →
      let b := scale H
      let a := radius b
      ContDiff ℝ smooth b ∧ ContDiff ℝ smooth a ∧ ContDiff ℝ smooth (height a) ∧
      (∀ r : ℝ, 0 < b r ∧ (H |r|)⁻¹ ≤ b r ∧ b r ≤ 1 ∧
        |deriv b r| ≤ 1 / 100 ∧ |deriv (deriv b) r| ≤ 1 / 100) ∧ Integrable b ∧
      (∀ r : ℝ, 0 < a r ∧ |deriv a r| < 1 / 2 ∧
        (deriv a r)^2 + (deriv (height a) r)^2 = 1 ∧
        |gaussianCurvature a r| ≤ (H |r|)^2) ∧ Integrable a ∧
      IsClosedEmbedding (surface a) ∧
      (∀ p : ℝ, 1 ≤ p → ∃ ε : ℝ, 0 < ε ∧
        ∀ u : CylinderCoordinates → ℝ, CompactCylinderTest u →
          ε ≤ smoothEnergy a p (fun q => 1 - u q)) ∧
      (∃ f : ℝ → ℝ, ContDiff ℝ smooth f ∧ FiniteRadialEnergy a f ∧
        Tendsto f atTop (𝓝 1) ∧ Tendsto f atBot (𝓝 1) ∧
        ∀ u : CylinderCoordinates → ℝ, CompactCylinderTest u → testPairing a f u = 0) := by
  sorry

end OMA.S_mo_191706
