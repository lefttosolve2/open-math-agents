import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Gaussian curvature of a geodesic swept by a Killing flow

Source: https://mathoverflow.net/questions/228842
Credit: question by Oliver Jones, proof by @siddsg7.

Use arclength s on the geodesic and flow time t. In a parallel orthonormal
frame along the geodesic, v is its constant unit tangent, J(s) is the
Killing field, and R(s) acts as R(·,v)v with Jacobi equation J″ = −RJ.
The Killing equation gives ⟨J′,v⟩ = 0. Use any C² extension off the segment.
At (s,t) the coordinate vectors are v and J(s) pushed forward by the
same isometry, so their metric is independent of t.

The first fundamental form below is ds² + f(s)² dt² for f = ‖J‖.
On each regular sheet the only possibly nonzero Christoffel symbols are
Γˢ_tt = −f f′ and Γᵗ_st = Γᵗ_ts = f′/f. The definition of gauss uses
Rˢ_tst / f². The sectional curvature in the tangent plane exceeds the
intrinsic curvature by the squared speed of the unit Jacobi direction.
The formula concerns the immersed surface at J ≠ 0. At a zero the
parametrization loses rank, and the image need not be a smooth surface.

Between any two consecutive zeros a distance L apart, the Gaussian
curvature actually attains π²/L². Additional interior zeros are allowed
in the lower bound for arbitrary isotropically conjugate endpoints.
-/

namespace OMA.S_mo_228842
open Set Real
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radius (J : ℝ → E) (s : ℝ) := ‖J s‖
def direction (J : ℝ → E) (s : ℝ) := ‖J s‖⁻¹ • J s
def gamma (f : ℝ → ℝ) (s : ℝ) := -(f s * deriv f s)
def gauss (J : ℝ → E) (s : ℝ) :=
  let f := radius J
  (deriv (gamma f) s - gamma f s * (deriv f s / f s)) / (f s)^2
def ambient (J : ℝ → E) (R : ℝ → E →L[ℝ] E) (s : ℝ) :=
  inner ℝ (R s (J s)) (J s) / ‖J s‖^2

def Claim : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (a b : ℝ) (v : F) (J : ℝ → F) (R : ℝ → F →L[ℝ] F),
    a < b → ‖v‖ = 1 → ContDiff ℝ 2 J → J a = 0 → J b = 0 →
    (∀ s ∈ Icc a b, inner ℝ (deriv J s) v = 0) →
    (∀ s ∈ Icc a b, deriv (deriv J) s = -(R s (J s))) →
    (∀ s ∈ Icc a b, ∀ u w : ℝ,
      ‖u • v + w • J s‖^2 = u^2 + radius J s ^ 2 * w^2) ∧
    (∀ s ∈ Icc a b, J s ≠ 0 →
      gauss J s = -deriv (deriv (radius J)) s / radius J s ∧
      gauss J s = ambient J R s - ‖deriv (direction J) s‖^2 ∧
      gauss J s ≤ ambient J R s ∧
      (gauss J s = ambient J R s ↔ deriv (direction J) s = 0)) ∧
    ((∀ s ∈ Ioo a b, J s ≠ 0) → ∃ s ∈ Ioo a b, gauss J s = (π/(b-a))^2) ∧
    ((∃ s ∈ Ioo a b, J s ≠ 0) → ∃ s ∈ Ioo a b, J s ≠ 0 ∧
      (π/(b-a))^2 ≤ gauss J s ∧ gauss J s ≤ ambient J R s)

end
theorem main : Claim := by
  sorry
end OMA.S_mo_228842
