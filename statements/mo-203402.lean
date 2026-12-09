import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.CompactOpen

/-!
# Connected components of the isometry group of a simply-connected homogeneous Lorentzian manifold

Source: https://mathoverflow.net/questions/203402

Let `(M, g)` be a finite-dimensional connected smooth Lorentzian manifold, and let `G` be its
group of isometries (smooth diffeomorphisms `φ : M → M` satisfying `φ^* g = g`), equipped with
its Lie group (compact-open) topology. For non-homogeneous simply-connected Lorentzian manifolds,
`G` can have infinitely many connected components (for example, the pullback to `ℝ²` of a generic
Lorentzian metric on the `2`-torus). This formalizes the remaining open question: if `(M, g)` is
both simply connected and homogeneous, can `G` still have infinitely many connected components?
-/

namespace OMA.S_mo_203402

universe u

/-- A smooth Lorentzian metric (signature `(-, +, ..., +)`) on a manifold `M` modeled on `ℝⁿ`. -/
structure LorentzianMetric (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] where
  toFun : ∀ x : M,
    TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) x →ₗ[ℝ]
      TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) x →ₗ[ℝ] ℝ
  symm : ∀ (x : M)
    (v w : TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) x),
    toFun x v w = toFun x w v
  smooth : ∀ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
    e ∈ atlas (EuclideanSpace ℝ (Fin n)) M →
    ∀ i j : Fin n,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y =>
          toFun (e.symm y)
            (mfderiv (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
              (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) e.symm y
              (EuclideanSpace.single i 1))
            (mfderiv (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
              (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) e.symm y
              (EuclideanSpace.single j 1)))
        e.target
  lorentzian : ∀ x : M,
    ∃ (b : Module.Basis (Fin n) ℝ
        (TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) x))
      (i₀ : Fin n),
      (∀ i j : Fin n, i ≠ j → toFun x (b i) (b j) = 0) ∧
      toFun x (b i₀) (b i₀) = -1 ∧
      (∀ i : Fin n, i ≠ i₀ → toFun x (b i) (b i) = 1)

/-- A smooth isometry (diffeomorphism `φ : M → M` with `φ^* g = g`) of a Lorentzian manifold. -/
structure LorentzIsometry {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (g : LorentzianMetric n M) where
  toFun : M → M
  invFun : M → M
  left_inv : Function.LeftInverse invFun toFun
  right_inv : Function.RightInverse invFun toFun
  smooth_toFun : ContMDiff (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) (⊤ : ℕ∞) toFun
  smooth_invFun : ContMDiff (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) (⊤ : ℕ∞) invFun
  pullback_eq : ∀ (x : M)
    (v w : TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) x),
    g.toFun (toFun x)
      (mfderiv (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) toFun x v)
      (mfderiv (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) toFun x w) =
    g.toFun x v w

/-- The compact-open topology on the isometry group `G` of `(M, g)`. -/
instance instTopologicalSpaceLorentzIsometry {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (g : LorentzianMetric n M) :
    TopologicalSpace (LorentzIsometry g) :=
  TopologicalSpace.induced
    (fun φ : LorentzIsometry g => ContinuousMap.mk φ.toFun φ.smooth_toFun.continuous)
    ContinuousMap.compactOpen

/-- A Lorentzian manifold `(M, g)` is homogeneous if its isometry group acts transitively on `M`. -/
def IsHomogeneous {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (g : LorentzianMetric n M) : Prop :=
  ∀ x y : M, ∃ φ : LorentzIsometry g, φ.toFun x = y

/-- Does there exist a finite-dimensional connected, simply-connected, homogeneous smooth
Lorentzian manifold whose isometry group has infinitely many connected components? -/
theorem main :
    ∃ (n : ℕ) (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) (⊤ : ℕ∞) M)
      (_ : ConnectedSpace M) (_ : SimplyConnectedSpace M) (g : LorentzianMetric n M),
      2 ≤ n ∧ IsHomogeneous g ∧ Infinite (ConnectedComponents (LorentzIsometry g)) := by
  sorry

end OMA.S_mo_203402
