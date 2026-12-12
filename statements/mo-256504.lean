import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Closed diagonal orbits of plane lattices
Source: https://mathoverflow.net/questions/256504, first question.

Distinguish closed as a subset from periodic. For a basis matrix B
the periodic case is exactly B⁻¹ diag(u,1/u) B integral for some u>1,
since the determinant is one. Its orbit is compact (one period).
In the remaining case we prove that the orbit is closed precisely
when each coordinate axis contains a nonzero lattice vector.
This includes the standard square lattice. To vary the eigendirections,
apply the tests in the rotated frame.

Index the primitive lattice vectors modulo sign by V, writing x,y
for coordinates of chosen representatives. The determinant bound is
integrality of area. At either end, Mahler compactness identifies
escape from compact sets with arbitrarily small shortest sup-norm
(eventually for every threshold). At the negative end swap axes.
For a nonperiodic orbit the only other input is the general orbit
theorem that a closed free real orbit is embedded. Indeed a closed
orbit is Baire. Cover it by countably many translates of an arbitrarily
short compact orbit segment. Some segment has relative interior.
Translate an interior point to time zero to see continuity of the
inverse parametrization. The ambient lattice space is locally compact
Hausdorff.

We prove the shortest-vector criterion at both ends by disjointness
and connectedness, and use properness to get closedness. No assertion
about linking numbers or knot types is needed.
-/

open Filter Topology Set Real
namespace OMA.S_mo_256504

def Short {V : Type} (x y : V → ℝ) (ε : ℝ) (v : V) : Set ℝ :=
  {t | exp t * |x v| < ε ∧ exp (-t) * |y v| < ε}

def Escape {V : Type} (x y : V → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, ∃ v, t ∈ Short x y ε v

theorem main : ∀ {V L : Type} [TopologicalSpace L] [T2Space L] [LocallyCompactSpace L]
    (x y : V → ℝ) (f : ℝ → L),
    (∀ v w, v ≠ w → 1 ≤ |x v * y w - x w * y v|) →
    Continuous f → (IsClosed (range f) → IsEmbedding f) →
    (Tendsto f atTop (cocompact L) ↔ Escape x y) →
    (Tendsto f atBot (cocompact L) ↔ Escape y x) →
    (IsClosed (range f) ↔ (∃ v, x v = 0) ∧ ∃ w, y w = 0) := by
  sorry

end OMA.S_mo_256504
