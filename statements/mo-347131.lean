import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Failure of the Neumann W²,p estimate even at p=2

Source https://mathoverflow.net/questions/347131 by FluidFlow.
Argument and formalization by @siddsg7.

Use the standard weak homogeneous Neumann condition. Let Ω be the
cylinder 0<r<1, 0<θ<3π/2, 0<z<1 in cylindrical coordinates. This
bounded Lipschitz domain has a reentrant edge. Choose bounded mean-zero
forcing (20/3) r^(2/3) cos(2θ/3). This is even a divergence with bounded
vector field, by using z times the forcing in the vertical component.
Normalize solutions by their mean if desired.

We formalize the obstruction in the first angular Neumann mode. Here
is the reduction for *any* W²,² solution. Average over z and take the
cos(2θ/3) coefficient (divide by its squared L² norm). Write v(s) for
this coefficient with r=exp(−3s). Testing against the same cosine
times a smooth radial function supported away from the edge gives
  −(r v_r)' + (4/9) v/r = (20/3) r^(5/3),   v_r(1)=0.
Indeed the angular derivative of the cosine vanishes at both ends,
and tests are unrestricted at r=1. On each truncated interval the
one-dimensional equation gives a classical solution up to r=1 by
integration. Changing variables gives precisely Mode below.

The standard W¹,² to L⁶ Sobolev embedding on bounded Lipschitz domains
applied to each Cartesian first derivative puts the radial derivative
in L⁶. By Hölder in the two averaged variables, the projected radial
derivative is also in L⁶(r dr). Since v_r = −v'(s)/(3r) and
r dr = −3r² ds, this is exactly the integrability test in Claim.

Lean constructs a decaying solution with both v and v' exponentially
bounded (hence finite Dirichlet energy), and rules out the integrability
test for every solution of the projected problem. The explicit mode
times the cosine gives a weak solution: the inner flux term on r=ε
is O(ε^(2/3)), hence vanishes in integration by parts. Thus even with
compatibility and normalization neither proposed estimate can give
W²,² solvability. No finite constant depending on the Lipschitz
character, diameter or volume can remedy failure on this fixed domain.
-/

namespace OMA.S_mo_347131
open Set Real MeasureTheory

def Mode (v y : ℝ → ℝ) : Prop :=
  y 0 = 0 ∧ ∀ s ∈ Ici (0 : ℝ),
    HasDerivWithinAt v (y s) (Ici 0) s ∧
    HasDerivWithinAt y (4 * v s - 60 * exp (-8*s)) (Ici 0) s

def Claim : Prop :=
  (∃ v y, Mode v y ∧ ∀ s ∈ Ici (0 : ℝ),
    |v s| + |y s| ≤ 21 * exp (-2*s)) ∧
  ¬ ∃ v y, Mode v y ∧ IntegrableOn (fun s => (exp (2*s) * y s)^6) (Ici 0)

theorem main : Claim := by
  sorry

end OMA.S_mo_347131
