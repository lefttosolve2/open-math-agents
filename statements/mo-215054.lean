import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Uniform control of the normals to all large geodesic spheres

Source: https://mathoverflow.net/questions/215054
Credit: question by matgaio, proof by @siddsg7.

In dimension at least two the answer is yes. We give explicit constants,
including for pairs on different spheres. We use the radial Riccati equation
suggested in the question. For the underlying geometric setup see also
Ralph Howard, https://ralphhoward.github.io/SemNotes/Notes/hopf_note.pdf,
on the Riccati equation without conjugate points.

The theorem uses parallel-frame data on the universal cover, as follows.
Compactness gives a lower sectional curvature bound −B and completeness.
Absence of conjugate points makes the exponential a covering and hence a
diffeomorphism upstairs. Along each ray, in parallel coordinates, the outward
shape operator S = Hessian of distance, extended by zero on the radial line,
is symmetric and defined at every positive radius. With R the radial curvature
endomorphism, S′ = −S² − R. These are precisely the inputs to Riccati.

For each pair take a minimizing segment γ on [0,1] with constant speed d.
In a parallel orthonormal frame along it, W represents the inward normal.
Away from the center W′ is −S applied to the velocity, writing each radial
equation in a frame matching the segment frame at the point in question.
Use a C¹ extension on a segment avoiding the center. The Sasaki length of a
lift V is the integral of √(d² + ‖V′‖²), so it bounds the distance between
the two lifted endpoints for any V avoiding zero. The function e t identifies
the nonzero frame coordinates with the slit fiber over γ t. Values at zero
are irrelevant. SegmentData encodes these geometric inputs without requiring
the segment to stay outside the ball. N may be extended arbitrarily at p.

Space for a perpendicular unit vector is the only dimension assumption.
In dimension one the universal cover of a circle is a line. At x = 2 and
y = −2 the inward normals are −1 and 1. The final assertion rules out even
a continuous path joining them in the slit bundle. This exception concerns
the intrinsic distance with the zero section deleted.
-/

namespace OMA.S_mo_215054
open Set
noncomputable section
abbrev Op (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Riccati (B : ℝ) (S R : ℝ → Op E) : Prop where
  symm : ∀ r, 0 < r → (S r).IsSymmetric
  lower : ∀ r, 0 < r → ∀ v, -B * ‖v‖^2 ≤ inner ℝ (R r v) v
  equation : ∀ r, 0 < r → ∀ v, HasDerivAt (fun t => S t v) (-(S r (S r v)) - R r v) r

def Perpendiculars (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ x : E, ‖x‖ = 1 → ∃ z : E, ‖z‖ = 1 ∧ inner ℝ z x = 0

/-- The length comparison for all lifts of a segment of speed d. -/
def SasakiFrame {T : Type} [MetricSpace T] (d : ℝ) (e : ℝ → E → T) : Prop :=
  ∀ V : ℝ → E, ContDiff ℝ 1 V → (∀ t ∈ Icc (0:ℝ) 1, V t ≠ 0) →
    dist (e 0 (V 0)) (e 1 (V 1)) ≤ ∫ t in (0:ℝ)..1, Real.sqrt (d^2 + ‖deriv V t‖^2)

def SegmentData (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M T : Type} [MetricSpace M] [MetricSpace T] (B : ℝ) (p : M) (N : M → T) : Prop :=
  ∀ x y, 1 < dist p x → 1 < dist p y →
    ∃ (γ : ℝ → M) (e : ℝ → E → T) (W : ℝ → E), γ 0 = x ∧ γ 1 = y ∧
      (∀ t ∈ Icc (0:ℝ) 1, dist x (γ t) = t * dist x y) ∧
      SasakiFrame (dist x y) e ∧
      (∀ t ∈ Icc (0:ℝ) 1, 0 < dist p (γ t) → ‖W t‖ = 1 ∧ e t (W t) = N (γ t)) ∧
      ((∀ t ∈ Icc (0:ℝ) 1, 0 < dist p (γ t)) →
        ContDiff ℝ 1 W ∧ ∀ t ∈ Icc (0:ℝ) 1,
          ∃ (S R : ℝ → Op E) (v : E), Riccati B S R ∧ ‖v‖ = dist x y ∧
            deriv W t = -S (dist p (γ t)) v)

def Claim : Prop :=
  (∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : ℝ), 0 ≤ B → ∀ S R : ℝ → Op F, Riccati B S R →
      ∀ r, (1:ℝ)/2 ≤ r → ‖S r‖ ≤ 4 + B/4) ∧
  (∀ (F M T : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MetricSpace M] [MetricSpace T] (B : ℝ), 0 ≤ B → Perpendiculars F →
    ∀ (p : M) (N : M → T), SegmentData F B p N →
    ∀ x y, 1 < dist p x → 1 < dist p y →
      dist (N x) (N y) ≤ (7 + B/4) * dist x y) ∧
  ¬ ∃ V : ℝ → ℝ, ContinuousOn V (Icc 0 1) ∧ V 0 = -1 ∧ V 1 = 1 ∧
      ∀ t ∈ Icc (0:ℝ) 1, V t ≠ 0

end
theorem main : Claim := by
  sorry
end OMA.S_mo_215054
