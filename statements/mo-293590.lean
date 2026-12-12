import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Two pathologies for topological circle actions on spheres
Source: https://mathoverflow.net/questions/293590

Let H be the Poincaré homology 3-sphere, with nontrivial fundamental
group. Use the Edwards–Cannon double suspension theorem Σ²H ≅ S⁵
(see R. Edwards, Suspensions of homology spheres, Part II,
https://arxiv.org/abs/math/0610573). In each join A * B act only on A.
The continuous action descends through the compact Hausdorff quotient.

1. Take A the circle acting on itself and B = ΣH. Then A * B = Σ³H
   is S⁶. Its fixed set is ΣH, not a manifold at the suspension tips.
2. Take A = H and B the circle with trivial action. In H = SU(2)/Γ,
   Γ the binary icosahedral group, let a circle act from the left.
   Stabilizers are finite, so no point is fixed by the whole circle.
   The ambient join is S⁵. The fixed circle is not locally flat.

First we compute the actual homeomorphism type of the fixed locus
from the join identifications, with t=0 at B. Then we prove the common
local obstruction. In (1) punctured tip neighborhoods are H × (0,r).
In (2) complementary neighborhoods along the fixed set are products
of these with an open arc. For any small such U inside a larger V
the inclusion admits a section slice of H in U and a projection to H
on V. A noncontractible loop in H therefore survives in V at arbitrarily
small scales. A punctured 4-ball, or a 5-ball minus a straight interval
through it, is simply connected. A chart of that kind between U and V
would contradict the second assertion (D is the parameter circle).
-/

open MulAction
namespace OMA.S_mo_293590

theorem main :
    (∀ {G A B X : Type} [Group G] [MulAction G A] [MulAction G X]
      [TopologicalSpace B] [CompactSpace B] [TopologicalSpace X] [T2Space X]
      (a₀ : A) (q : A → B → unitInterval → X),
      (∀ a : A, ∃ g : G, g • a ≠ a) →
      (∀ x, ∃ a b t, q a b t = x) →
      (∀ g : G, ∀ a b t, g • q a b t = q (g • a) b t) →
      (∀ a b a' b' t, q a b t = q a' b' t ↔
        (t = 0 ∨ a = a') ∧ (t = 1 ∨ b = b')) →
      Continuous (fun b => q a₀ b 0) →
      Nonempty (B ≃ₜ ↥(fixedPoints G X))) ∧
    ∀ {D H U V : Type} [TopologicalSpace D] [TopologicalSpace H]
      [TopologicalSpace U] [TopologicalSpace V] (f : C(D,H))
      (s : C(H,U)) (i : C(U,V)) (p : C(V,H)),
      (∀ x, p (i (s x)) = x) →
      (∀ x, ¬ f.Homotopic (ContinuousMap.const D x)) →
      ∃ γ : C(D,U), ∀ y, ¬ (i.comp γ).Homotopic (ContinuousMap.const D y) := by
  sorry

end OMA.S_mo_293590
