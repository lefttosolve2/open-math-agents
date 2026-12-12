import Mathlib

/-!
# Invariance of manifold interiors in arbitrary codimension

Source: https://mathoverflow.net/questions/372810/
Credit: @treybeathard-jpg

The local set S can be any relatively open patch of the manifold interior.
For a global answer write the patch as C \\ B with C and B closed. For the
interior of a closed embedded manifold with boundary use C = M and B = ∂M.
For a smaller patch its omitted edges must also be accounted for.

The first clause turns ordinary chart tangency into the curve condition.
For the second clause take E = EuclideanSpace ℝ (Fin d) and any solution
of the integral equation. Local tangency on S gives a positive time interval
in S. For the global result one needs forward tangency on C and backward
tangency on B. The latter follows from ordinary tangency on a smooth boundary
by changing the sign of a chart vector. The last estimate measures how far a
trajectory starting off B must stay from B. No ambient interior is used.
-/

namespace OMA.S_mo_372810

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A right velocity of a curve in S at y. The time origin s is arbitrary.
One can extend a curve beyond any small right neighborhood by the value y. -/
def RightVelocity (S : Set E) (y w : E) : Prop :=
  ∀ s : ℝ, ∃ g : ℝ → E, g s = y ∧ HasDerivWithinAt g w (Ici s) s ∧
    ∀ r ≥ s, g r ∈ S

/-- A uniformly space-Lipschitz field on a finite time interval. -/
def SpatialBound (v : ℝ → E → E) (T L : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x y, ‖v t x - v t y‖ ≤ L * dist x y

/-- The differential form of the integral curve on the closed interval. -/
def Trajectory (v : ℝ → E → E) (T : ℝ) (X : ℝ → E) : Prop :=
  ContinuousOn X (Icc 0 T) ∧
  ∀ t ∈ Icc 0 T, HasDerivWithinAt X (v t (X t)) (Icc 0 T) t

/-- Local invariance, global invariance and a quantitative barrier. -/
theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E],
    (∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {S : Set E} (φ : F → E) (p u : F) (D : F →L[ℝ] E),
      HasFDerivAt φ D p → (∀ᶠ q in 𝓝 p, φ q ∈ S) → RightVelocity S (φ p) (D u)) ∧
    (∀ (v : ℝ → E → E) (T L : ℝ) (X : ℝ → E),
      0 < T → 0 ≤ L → SpatialBound v T L →
      (∀ y, ContinuousOn (fun s => v s y) (Icc 0 T)) →
      ContinuousOn X (Icc 0 T) →
      (∀ t ∈ Icc 0 T, X t = X 0 + ∫ s in (0:ℝ)..t, v s (X s)) →
      (∀ S : Set E, IsLocallyClosed S →
        (∀ s ∈ Ico 0 T, ∀ y ∈ S, RightVelocity S y (v s y)) →
        X 0 ∈ S → ∃ δ ∈ Ioc 0 T, ∀ t ∈ Icc 0 δ, X t ∈ S) ∧
      (∀ C B : Set E, IsClosed C → IsClosed B →
        (∀ s ∈ Ico 0 T, ∀ y ∈ C, RightVelocity C y (v s y)) →
        (∀ s ∈ Ioc 0 T, ∀ y ∈ B, RightVelocity B y (-v s y)) →
        X 0 ∈ C \ B → ∀ t ∈ Icc 0 T, X t ∈ C \ B ∧
          infDist (X 0) B ≤ infDist (X t) B * Real.exp (L * t))) := by
  sorry

end OMA.S_mo_372810
