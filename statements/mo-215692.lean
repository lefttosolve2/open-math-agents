import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Obstruction at the sharp Rellich constant

Source https://mathoverflow.net/questions/215692 by Hheepp.
Argument and formalization by @siddsg7.

There is no such general existence theorem. In particular on the unit
ball, in every dimension N≥5, there is no positive finite H²-energy
Navier solution. In fact the obstruction is local for nonnegative
superharmonic supersolutions on any neighborhood of the pole.
The following is the one-dimensional theorem for the spherical mean,
with the full critical cancellation and an arbitrary nonnegative
remainder. No radial symmetry of the proposed solution is required.

Take a=(N−4)/2, b=a(a+2)=N(N−4)/4, and write the spherical mean as
r^(−a) w(t) where t=−log r. Then the radial Laplacian acts by
r^(−a−2)(D²−2D−b) on w. The second application acts by
r^(−a−4)(D²+2D−b) on the new profile. Thus after subtracting b²u/r⁴
the exact expression is Y'' for Y=w''−(2b+4)w, with the common
positive radial factor removed. The source contributes the nonnegative
spherical mean times r^(a+4). These identities hold in distributions
by testing on annuli. The source is locally integrable there by the
critical Sobolev embedding and hence Y is convex, w is C² locally.
The theorem uses precisely this convexity to include weak solutions.

On the ball w(0)=0 and w≥0. The first conclusion already suffices and
does not require the extra Navier condition. For the stronger local
conclusion, superharmonicity gives a strictly positive lower bound on
the mean on any sufficiently small concentric ball by the mean value
inequality. For a positive Navier solution, −Δu≥0 by the maximum
principle for the second Dirichlet equation. The lower bound translates
to w(t) ≥ δ exp(−a t), after rescaling the small ball to radius one.

Both w and Y are in L² of the half-line. Indeed cut u off near the
pole and apply Rellich to u and Hardy to its first derivatives:
u/r², ∇u/r and Δu are in L² locally across zero. Spherical averaging
and dr/r = −dt give w, w', w'' in L², using the first Laplacian
formula above. The outer annulus is harmless for an H² function.

The asserted norm equivalence also contradicts sharpness: it would
bound the difference of the two quadratic terms below by a fixed
positive multiple of the first, improving the sharp constant.
The obstruction here concerns finite H² energy, not the larger
completion for the degenerate difference norm.
-/

namespace OMA.S_mo_215692
open Set MeasureTheory Real

def Claim : Prop :=
  ∀ (a : ℝ), 0 < a →
    let C := 2 * (a*(a+2)) + 4
    ∀ w v Y : ℝ → ℝ,
    IntegrableOn (fun x => w x ^ 2) (Ioi 0) →
    IntegrableOn (fun x => Y x ^ 2) (Ioi 0) →
    ConvexOn ℝ (Ioi 0) Y →
    (∀ x ∈ Ioi (0:ℝ), HasDerivAt w (v x) x ∧ HasDerivAt v (Y x + C * w x) x) →
    (∀ x ∈ Ioi (0:ℝ), 0 ≤ w x) →
    (ContinuousOn w (Ici 0) → w 0 = 0 → ∀ x ∈ Ioi (0:ℝ), w x = 0) ∧
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ioi (0:ℝ), δ * exp (-a*x) ≤ w x

theorem main : Claim := by
  sorry

end OMA.S_mo_215692
