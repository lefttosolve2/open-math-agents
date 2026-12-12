import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring

/-!
# Global coordinates for locally conformal maps
Source: https://mathoverflow.net/questions/53360, question 1 and the disk update.

On a fixed open set the holomorphic functions H form a Fréchet space:
use sup seminorms on a countable compact exhaustion and Weierstrass
convergence. The identity chart gives a smooth manifold with tangent H.
For a simply connected plane domain (in particular the disk) we give
global manifold coordinates on the locally conformal maps. No global
injectivity is imposed. Fix a basepoint p. The coordinates are
  (f(p), f'(p), f''/f') in ℂ × ℂ* × H.
They give the subspace topology and are an open chart in the product
Fréchet space. In particular transporting the smooth structure by
this chart suffices. The locus is not closed (z/n tends to zero).

We use H in its topological ring operations. A unit is a holomorphic
function without zeros. C inserts constants, ev evaluates at p, D is
differentiation, P the primitive vanishing at p, E h = exp(P h).
The hypotheses are the elementary calculus identities and continuity:
Cauchy estimates for D, integration on compact families of paths for P,
and uniform convergence on compacta for exp and for reciprocals on units.
The proof constructs both directions and checks continuity.

Finally the affine lines contained in the locus are precisely the
constant translations of a conformal map. Apply the last assertion at
each p to see that the direction has zero derivative everywhere.
-/

namespace OMA.S_mo_53360

theorem main : ∀ {H : Type} [CommRing H] [TopologicalSpace H] [IsTopologicalRing H]
    (C : ℂ →+* H) (ev : H →+* ℂ) (D : H →+ H) (P E : H → H),
    Continuous C → Continuous ev → Continuous D → Continuous P → Continuous E →
    Continuous (fun u : {u : H // IsUnit u} => Ring.inverse u.val) →
    (∀ a, ev (C a) = a) → (∀ a, D (C a) = 0) →
    (∀ f g, D (f*g) = D f * g + f * D g) →
    (∀ h, D (P h) = h) → (∀ h, ev (P h) = 0) →
    (∀ f, P (D f) = f - C (ev f)) →
    (∀ h, IsUnit (E h)) → (∀ h, ev (E h) = 1) →
    (∀ h, D (E h) = h * E h) → (∀ h, E (-h) * E h = 1) →
    (∃ e : {f : H // IsUnit (D f)} ≃ₜ ℂ × {b : ℂ // b ≠ 0} × H,
      ∀ f, (e f).1 = ev f.val ∧ (e f).2.1.val = ev (D f.val) ∧
        (e f).2.2 = D (D f.val) * Ring.inverse (D f.val)) ∧
    ∀ f u, (∀ c, IsUnit (D (f + C c * u))) → ev (D u) = 0 := by
  sorry

end OMA.S_mo_53360
