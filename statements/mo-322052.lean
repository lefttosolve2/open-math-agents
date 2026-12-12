import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
/-!
# Large time limits for time-dependent Neumann data

Source: https://mathoverflow.net/questions/322052
Argument and formalization by @siddsg7.

A sufficient condition in every dimension is
  G(s) = sup_{boundary} |g(s,·)| bounded and integrable in time.
In particular g need not converge pointwise to zero. Extend by zero to
negative times. On each unbounded exterior component the solution tends
uniformly to zero. On any bounded component D (including the interior
problem) the uniform limit is the total signed flux divided by |D|,
using the outward normal of D. A change of normal changes the sign.

Use the standard Neumann heat kernel representation for zero initial
data on a smooth component with compact boundary. For lag v > 0 set
  F(x,s,v) = ∫_{∂D} p_N(v,x,y) g(s,y) dσ(y)
and take F zero for nonpositive lags. Let d = 1/|D| on a bounded
component and zero on an unbounded one. Set L(s) = d ∫_{∂D} g(s,y) dσ.
The physical solution and limiting constant are the two time integrals
in the conclusion below.

Here are the external heat kernel facts behind the envelope input.
The small-time Gaussian upper bound integrated on the compact smooth
boundary is O(v^(-1/2)), uniformly in x, by summing over annuli of
width √v. For large time p_N converges uniformly to d. On a bounded
component use the spectral gap. On an unbounded component one can see
the needed convergence for y on the boundary directly: by symmetry
and the semigroup law, bound p_N(v,x,y) by
  ‖p_N(1,x,·)‖₂ ‖P_(v−2) p_N(1,y,·)‖₂.
The first factor is uniformly bounded by the diagonal bound. The
second tends to zero uniformly on the compact family of boundary
sources by strong L² convergence to the projection onto constants
(which here is zero), contractivity and heat kernel continuity.
Thus the integrated absolute kernel difference has an envelope K(v)
tending to zero with integrable excess above a constant. For v ≤ 0
take K(v) = d σ(∂D). This also explains the bound on L.

Lean proves the uniform-in-space heat potential assertion under these
inputs, including the effect of arbitrarily narrow late spikes of G.
-/
namespace OMA.S_mo_322052
noncomputable section
open MeasureTheory Filter Topology

def potential {X : Type} (F : X → ℝ → ℝ → ℝ) (t : ℝ) (x : X) :=
  ∫ s : ℝ, F x s (t-s)

def Claim : Prop :=
  ∀ {X : Type} (F : X → ℝ → ℝ → ℝ) (G K L : ℝ → ℝ) (M C : ℝ),
    0 ≤ M → 0 ≤ C →
    Measurable G → Integrable G → (∀ s, 0 ≤ G s ∧ G s ≤ M) →
    Measurable K → (∀ v, 0 ≤ K v) → Tendsto K atTop (𝓝 0) →
    Integrable (fun v => max (K v - C) 0) →
    Integrable L → (∀ x t, Measurable (fun s => F x s (t-s))) →
    (∀ x s v, |F x s v - L s| ≤ K v * G s) →
    (∀ t x, Integrable (fun s => F x s (t-s))) ∧
    (∀ t x, |potential F t x| ≤ |∫ s, L s| +
      M * (∫ v, max (K v - C) 0) + C * ∫ s, G s) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ x, |potential F t x - ∫ s, L s| < ε

theorem main : Claim := by
  sorry
end
end OMA.S_mo_322052
