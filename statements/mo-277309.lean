import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Integrations of transitive Lie algebroids
https://mathoverflow.net/questions/277309/lie-groupoid-of-a-transitive-lie-algebroid

For a Lie groupoid, its associated Lie algebroid has fiber the kernel of
the source differential at the unit. The anchor is the restriction of the
target differential to that kernel. The question asks whether surjectivity
of the anchor forces arrows between every pair of objects.
-/

namespace OMA.S_mo_277309

open scoped Manifold ContDiff

variable {E F H K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
  (M G : Type) [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace G] [ChartedSpace K G]

structure LieGroupoid where
  source : G → M
  target : G → M
  unit : M → G
  inv : G → G
  mul : G → G → G
  smooth_source : ContMDiff J I ∞ source
  smooth_target : ContMDiff J I ∞ target
  smooth_unit : ContMDiff I J ∞ unit
  smooth_inv : ContMDiff J J ∞ inv
  smooth_mul : ContMDiffOn (J.prod J) J ∞
    (fun p : G × G => mul p.1 p.2) {p | target p.1 = source p.2}
  submersive_source : ∀ g, Function.Surjective (mfderiv J I source g)
  source_unit : ∀ x, source (unit x) = x
  target_unit : ∀ x, target (unit x) = x
  source_inv : ∀ g, source (inv g) = target g
  target_inv : ∀ g, target (inv g) = source g
  source_mul : ∀ g h, target g = source h → source (mul g h) = source g
  target_mul : ∀ g h, target g = source h → target (mul g h) = target h
  left_unit : ∀ g, mul (unit (source g)) g = g
  right_unit : ∀ g, mul g (unit (target g)) = g
  left_inv : ∀ g, mul (inv g) g = unit (target g)
  right_inv : ∀ g, mul g (inv g) = unit (source g)
  mul_assoc : ∀ g h k, target g = source h → target h = source k →
    mul (mul g h) k = mul g (mul h k)

theorem main :
    ∀ {E F H K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] [TopologicalSpace H] [TopologicalSpace K]
      (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
      [I.Boundaryless] [J.Boundaryless]
      (M G : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace H M] [IsManifold I ∞ M]
      [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace K G] [IsManifold J ∞ G]
      (L : LieGroupoid I J M G),
      (∀ (x : M) (w : TangentSpace I x),
        ∃ v : TangentSpace J (L.unit x),
          mfderiv J I L.source (L.unit x) v = 0 ∧
          mfderiv J I L.target (L.unit x) v = w) →
      ∀ x y : M, ∃ g, L.source g = x ∧ L.target g = y := by
  sorry

end OMA.S_mo_277309
