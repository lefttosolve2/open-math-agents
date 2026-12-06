import Mathlib

/-!
# Infinite-horizon tracking for the heat equation

The objective penalizes the squared heat-equation residual and the squared
distance to a fixed spatial target on the whole positive-time cylinder.
In every finite dimension, every classical competitor has infinite action
when the target is nonharmonic. For a harmonic target the stationary profile
attains zero and is the unique minimizer on the cylinder. The displayed
minimization imposes no additional trace. The infinite-action obstruction
also holds after restricting the set of competitors. The conclusion about
attainment still holds in any class admitting the stationary profile.

Original MathOverflow question by AB_IM
https://mathoverflow.net/questions/363229/modified-variational-formulation-of-heat-equation
-/
noncomputable section
open scoped ENNReal
open Real Set MeasureTheory Filter Topology Function

namespace OMA.S_mo_363229

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def dir {n : ℕ} (v : Space n) (f : Space n → ℝ) (x : Space n) := fderiv ℝ f x v

/-- Sum of the second derivatives along the Cartesian coordinate vectors. -/
def lap {n : ℕ} (f : Space n → ℝ) (x : Space n) :=
  ∑ i : Fin n, dir (EuclideanSpace.single i 1) (dir (EuclideanSpace.single i 1) f) x

def cylinder (n : ℕ) : Set (ℝ × Space n) := Ioi 0 ×ˢ univ

def timeD {n : ℕ} (u : ℝ → Space n → ℝ) (t : ℝ) (x : Space n) :=
  deriv (fun s ↦ u s x) t

/-- Classical competitors on the open positive-time cylinder. -/
structure Regular {n : ℕ} (u : ℝ → Space n → ℝ) : Prop where
  continuous : ContinuousOn u.uncurry (cylinder n)
  timeContinuous : ContinuousOn (timeD u).uncurry (cylinder n)
  spaceSmooth : ∀ t > 0, ContDiff ℝ 2 (u t)
  timeSmooth : ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t
  lapContinuous : ContinuousOn (fun z ↦ lap (u z.1) z.2) (cylinder n)

def residual {n : ℕ} (u : ℝ → Space n → ℝ) (z : ℝ × Space n) :=
  timeD u z.1 z.2 - lap (u z.1) z.2

def tracking {n : ℕ} (u : ℝ → Space n → ℝ) (f : Space n → ℝ) (z : ℝ × Space n) :=
  u z.1 z.2 - f z.2

def action {n : ℕ} (u : ℝ → Space n → ℝ) (f : Space n → ℝ) : ℝ≥0∞ :=
  (∫⁻ z in cylinder n, ENNReal.ofReal ((residual u z)^2)) +
  (∫⁻ z in cylinder n, ENNReal.ofReal ((tracking u f z)^2))

theorem main :
    ∀ (n : ℕ) (f : Space n → ℝ), ContDiff ℝ 2 f →
      ((¬ ∀ x, lap f x = 0) → ∀ u, Regular u → action u f = ⊤) ∧
      ((∀ x, lap f x = 0) →
        Regular (fun _ ↦ f) ∧ action (fun _ ↦ f) f = 0 ∧
        ∀ u, Regular u → (∀ v, Regular v → action u f ≤ action v f) →
          ∀ t > 0, ∀ x, u t x = f x) := by
  sorry

end OMA.S_mo_363229
