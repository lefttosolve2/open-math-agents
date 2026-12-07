import Mathlib

/-!
# On "graphs" of foliations

Source: https://mathoverflow.net/questions/433051

Let `M` be a smooth (`C^∞`, second-countable, Hausdorff, boundaryless) `n`-manifold and let
`F = {F_m}_{m ∈ M}` be a regular smooth `k`-dimensional foliation of `M` (J. M. Lee,
*Introduction to Smooth Manifolds*, 2nd ed., Ch. 19, pp. 500–501). Define the foliation "graph"
(leaf relation) `S := ⋃_{m ∈ M} {m} × F_m ⊆ M × M`. The question asks whether `S` is always at
least a smoothly immersed submanifold of `M × M` in the sense of Edit 1 (Lee, 2nd ed., pp. 108,
113–114), i.e., admits a topology and smooth manifold structure making the inclusion
`S ↪ M × M` a smooth immersion (and, if so, whether `S` is moreover weakly embedded or a leaf of
a foliation of `M × M`). Since every leaf of a foliation is weakly embedded and every weakly
embedded submanifold is an immersed submanifold, the statement below formalizes whether `S` is
always an immersed submanifold of `M × M` (a negative answer simultaneously settles all three
parts in the negative).
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_433051

/-- A subset `S` of a smooth manifold `N` (with model with corners `IN`) is a `d`-dimensional
smoothly immersed submanifold if `S` admits a second-countable Hausdorff topology and a `C^∞`
`d`-manifold structure making the inclusion `Subtype.val : S → N` a `C^∞` immersion
(J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., pp. 108, 113). -/
def IsImmersedSubmanifoldOf {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN)
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] (S : Set N) (d : ℕ) : Prop :=
  ∃ (tS : TopologicalSpace S) (cS : @ChartedSpace (EuclideanSpace ℝ (Fin d)) _ S tS),
    letI : TopologicalSpace S := tS
    letI : ChartedSpace (EuclideanSpace ℝ (Fin d)) S := cS
    T2Space S ∧ SecondCountableTopology S ∧ IsManifold (𝓡 d) ∞ S ∧
      ContMDiff (𝓡 d) IN ∞ (Subtype.val : S → N) ∧
      ∀ x : S, Function.Injective (mfderiv (𝓡 d) IN (Subtype.val : S → N) x)

/-- A subset `S` of a smooth manifold `N` is an immersed submanifold if it is a `d`-dimensional
smoothly immersed submanifold for some `d : ℕ`. -/
def IsImmersedSubmanifold {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN)
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] (S : Set N) : Prop :=
  ∃ d : ℕ, IsImmersedSubmanifoldOf IN S d

/-- A smooth flat chart of dimension `k` for a leaf family `F : M → Set M` on an `n`-manifold `M`:
a `C^∞` coordinate chart `e` mapping an open subset of `M` diffeomorphically onto an open
coordinate cube `{x ∈ ℝ^n | ∀ i, |x i| < r}` (`r > 0`) in which every leaf `F m` intersects
`e.source` in a (possibly empty) countable union of `k`-dimensional slices
`{q ∈ e.source | ∀ i ≥ k, e q i = c i}` (J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed.,
Ch. 19, pp. 500–501). -/
def IsFlatChartFor (n k : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (F : M → Set M)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∃ r : ℝ, 0 < r ∧ e.target = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| < r}) ∧
  ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source ∧
  ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
  ∀ m : M,
    (∀ q ∈ F m ∩ e.source, ∀ q' ∈ e.source,
      (∀ i : Fin n, k ≤ i.1 → e q' i = e q i) → q' ∈ F m) ∧
    {c : {i : Fin n // k ≤ i.1} → ℝ |
      ∃ q ∈ F m ∩ e.source, ∀ i : {i : Fin n // k ≤ i.1}, e q i.1 = c i}.Countable

/-- An indexed family `F : M → Set M` is a regular smooth `k`-dimensional foliation of an
`n`-dimensional smooth manifold `M` if `k ≤ n`, `F m` is the leaf through `m` partitioning `M` into
equivalence classes, every point of `M` admits a smooth flat chart for `F`, and every leaf `F m`
carries a connected `k`-dimensional smoothly immersed submanifold structure in which the plaques of
every smooth flat chart are open (J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Ch. 19,
pp. 500–501). -/
def IsRegularSmoothFoliation (n k : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (F : M → Set M) : Prop :=
  k ≤ n ∧
  (∀ m : M, m ∈ F m) ∧
  (∀ m₁ m₂ : M, m₂ ∈ F m₁ → F m₁ = F m₂) ∧
  (∀ p : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
    p ∈ e.source ∧ IsFlatChartFor n k F e) ∧
  ∀ m : M,
    ∃ (tL : TopologicalSpace (F m))
      (cL : @ChartedSpace (EuclideanSpace ℝ (Fin k)) _ (F m) tL),
      letI : TopologicalSpace (F m) := tL
      letI : ChartedSpace (EuclideanSpace ℝ (Fin k)) (F m) := cL
      T2Space (F m) ∧ SecondCountableTopology (F m) ∧ ConnectedSpace (F m) ∧
        IsManifold (𝓡 k) ∞ (F m) ∧
        ContMDiff (𝓡 k) (𝓡 n) ∞ (Subtype.val : F m → M) ∧
        (∀ x : F m, Function.Injective (mfderiv (𝓡 k) (𝓡 n) (Subtype.val : F m → M) x)) ∧
        ∀ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
          IsFlatChartFor n k F e →
          ∀ c : {i : Fin n // k ≤ i.1} → ℝ,
            IsOpen {x : F m | x.1 ∈ e.source ∧
              ∀ i : {i : Fin n // k ≤ i.1}, e x.1 i.1 = c i}

/-- The "graph" (leaf relation) `S := ⋃_{m ∈ M} {m} × F_m ⊆ M × M` of a foliation `F`. -/
def foliationGraph {M : Type*} (F : M → Set M) : Set (M × M) :=
  ⋃ m : M, ({m} : Set M) ×ˢ F m

/-- For every smooth manifold `M` and every regular smooth foliation `F` of `M`, is
`S = ⋃_{m ∈ M} {m} × F_m` an immersed submanifold of `M × M`? -/
theorem main :
    ∀ (n k : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 n) ∞ M]
      (F : M → Set M),
      IsRegularSmoothFoliation n k F →
      IsImmersedSubmanifold ((𝓡 n).prod (𝓡 n)) (foliationGraph F) := by
  sorry

end OMA.S_mo_433051
