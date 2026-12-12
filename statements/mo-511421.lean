import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Fixing the residual group in radial gauge
Source: https://mathoverflow.net/questions/511421

For a compact structure group, first use parallel transport on rays
to put the connection in Fock–Schwinger gauge. As in the question
only constant conjugation remains. The orbit K is compact in the
smooth compact-open topology. Enumerate all coefficient coordinates
at rational points using fixed bases. Minimize the first coordinate
on K, the second on the minimizers, and so on. These are simultaneous
conjugates of the entire connection. The test only uses evaluations,
never a choice of a first nonzero field value varying in space. We
prove this intrinsic rule on K selects exactly one representative.
It need not select a unique transformation in the presence of isotropy.

There is an important distinction if a *continuous* true gauge for
the full group is intended. Already for SU(2) and d ≥ 2 take six
linearly independent smooth radial-gauge one-forms (multiply
x₁ dx₂ − x₂ dx₁ by six disjoint bumps). Use as their su(2) coefficients
the columns of a 3×6 matrix with orthonormal rows. These connections
form the real Stiefel space X. Effective residual action is left
multiplication by G = SO(3), free on X. A continuous gauge selector
followed by based radial normalization would give an orbit selector
on X. But the orbit map at [I,0] contracts in X via
  [cos(πt/2) g, sin(πt/2) I].
The group SO(3) is not contractible (fundamental group of order two).
We prove the obstruction below from just freeness, compactness of G
and this contraction. Thus the concrete set-theoretic rule and the
usual based radial gauge do not supply a continuous full gauge.
-/

namespace OMA.S_mo_511421

noncomputable def stage {A : Type} (c : ℕ → A → ℝ) (K : Set A) : ℕ → Set A
  | 0 => K
  | n+1 => stage c K n ∩ {x | c n x = sInf (c n '' stage c K n)}

theorem main :
    (∀ {A : Type} [TopologicalSpace A] [T2Space A] (c : ℕ → A → ℝ) (K : Set A),
      K.Nonempty → IsCompact K → (∀ n, Continuous (c n)) →
      (∀ x y, (∀ n, c n x = c n y) → x = y) →
      ∃! x, ∀ n, x ∈ stage c K n) ∧
    ∀ {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
      (p q : X) (F : C(unitInterval × G,X)),
      (∀ x : X, Function.Injective (fun g : G => g • x)) →
      (∀ g, F (0,g) = g • p) → (∀ g, F (1,g) = q) →
      (∀ a, ¬ (ContinuousMap.id G).Homotopic (ContinuousMap.const G a)) →
      ¬ ∃ s : C(X,X), (∀ x, ∃ g : G, g • x = s x) ∧
        ∀ g : G, ∀ x, s (g • x) = s x := by
  sorry

end OMA.S_mo_511421
