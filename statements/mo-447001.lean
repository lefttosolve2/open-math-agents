import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Intersection of n-dimensional minimal surfaces with two-dimensional planes

Source: https://mathoverflow.net/questions/447001

For a smoothly embedded two-dimensional minimal surface `M² ⊂ ℝ³` and a plane `P`
meeting `M` tangentially at `p` (with `P` not locally contained in `M`), locally
near `p` the intersection `M ∩ P` is a union of a positive even number of smooth
arcs meeting at `p` at equal angles. The question asks whether a similar description
holds for an `n`-dimensional smoothly embedded minimal surface `Mⁿ ⊂ ℝ^(n+k)`
intersected tangentially with a two-dimensional plane `P`.

We formalize three core aspects of the `n = 2` description already in codimension
`k = 1` (for closed, connected, smoothly embedded minimal hypersurfaces
`M ⊂ ℝ^(n+1)` with `n ≥ 2` and a two-dimensional affine plane `P` tangent to `M`
at `p` not locally contained in `M`):
1. `NonIsolatedProperty`: `p` is never an isolated point of `M ∩ P`.
2. `EqualAnglesProperty`: whenever `M ∩ P` admits a local `C^∞` arc decomposition
   around `p` whose unit initial velocities realize the unit tangent cone of `M ∩ P`
   at `p`, there are evenly many arcs and their unit tangent directions are equally
   spaced in angle in `P`.
3. `DistinctTangentsProperty`: whenever `p` is not an isolated point of `M ∩ P`,
   `M ∩ P` admits a local arc decomposition around `p` into finitely many arcs with
   pairwise distinct unit initial velocities (so no two distinct branches meet at
   angle `0`).

`main` asserts the disjunction `NonIsolatedProperty ∨ EqualAnglesProperty ∨
DistinctTangentsProperty`; refuting `main` simultaneously disproves all three.
-/

open Filter Topology

namespace OMA.S_mo_447001

/-- Ambient Euclidean space `ℝ^(n+1)`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The Euclidean gradient of `f : ℝ^(n+1) → ℝ` at `x`. -/
noncomputable def grad {n : ℕ} (f : E n → ℝ) (x : E n) : E n :=
  WithLp.toLp 2 (fun i : Fin (n + 1) => fderiv ℝ f x (EuclideanSpace.single i 1))

/-- The unit normal vector field associated to a defining function `f`. -/
noncomputable def unitNormal {n : ℕ} (f : E n → ℝ) (x : E n) : E n :=
  ‖grad f x‖⁻¹ • grad f x

/-- The Euclidean divergence of a vector field `V : ℝ^(n+1) → ℝ^(n+1)` at `x`. -/
noncomputable def divergence {n : ℕ} (V : E n → E n) (x : E n) : ℝ :=
  ∑ i : Fin (n + 1), (fderiv ℝ V x (EuclideanSpace.single i 1)) i

/-- `f` is a local smooth regular defining function for `M` on the open set `U`. -/
def IsRegularDefiningFn {n : ℕ} (M U : Set (E n)) (f : E n → ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
    (∀ x ∈ U, grad f x ≠ 0) ∧ M ∩ U = {x ∈ U | f x = 0}

/-- `M ⊂ ℝ^(n+1)` is a closed, connected, smoothly embedded minimal hypersurface:
every point has a local `C^∞` regular defining function whose unit normal vector
field has vanishing divergence along `M` (zero mean curvature). -/
def IsSmoothMinimalHypersurface {n : ℕ} (M : Set (E n)) : Prop :=
  IsClosed M ∧ IsConnected M ∧
    ∀ p ∈ M, ∃ (U : Set (E n)) (f : E n → ℝ),
      p ∈ U ∧ IsRegularDefiningFn M U f ∧
      ∀ x ∈ M ∩ U, divergence (unitNormal f) x = 0

/-- `P` is a two-dimensional affine plane passing through `p ∈ M` and contained in
the tangent hyperplane `T_p M`. -/
def IsTangentTwoPlane {n : ℕ} (M : Set (E n)) (p : E n)
    (P : AffineSubspace ℝ (E n)) : Prop :=
  p ∈ M ∧ p ∈ P ∧ Module.finrank ℝ P.direction = 2 ∧
    ∀ (U : Set (E n)) (f : E n → ℝ),
      p ∈ U → IsRegularDefiningFn M U f →
      ∀ v ∈ P.direction, inner ℝ (grad f p) v = 0

/-- `M` locally contains `P` near `p`. -/
def LocallyContains {n : ℕ} (M : Set (E n)) (p : E n)
    (P : AffineSubspace ℝ (E n)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Metric.ball p r ∩ (P : Set (E n)) ⊆ M

/-- `p` is an accumulation point of `M ∩ P` (not an isolated point). -/
def NonIsolatedAt {n : ℕ} (M : Set (E n)) (p : E n)
    (P : AffineSubspace ℝ (E n)) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ q ∈ M ∩ (P : Set (E n)), q ≠ p ∧ dist q p < r

/-- The unit tangent cone of a set `S` at `p`: all limits of unit secant vectors
`(q_k - p) / ‖q_k - p‖` along sequences `q_k ∈ S \ {p}` converging to `p`. -/
def unitTangentCone {n : ℕ} (S : Set (E n)) (p : E n) : Set (E n) :=
  {w : E n | ‖w‖ = 1 ∧
    ∃ q : ℕ → E n, (∀ k, q k ∈ S ∧ q k ≠ p) ∧
      Tendsto q atTop (𝓝 p) ∧
      Tendsto (fun k => ‖q k - p‖⁻¹ • (q k - p)) atTop (𝓝 w)}

/-- A local decomposition of `M ∩ P` near `p` into `m ≥ 1` arcs emanating from `p`
with pairwise distinct unit initial velocities `w i`. -/
def IsLocalArcDecomp {n : ℕ} (M : Set (E n)) (p : E n)
    (P : AffineSubspace ℝ (E n)) (m : ℕ) (δ : ℝ)
    (γ : Fin m → ℝ → E n) (w : Fin m → E n) : Prop :=
  0 < m ∧ 0 < δ ∧
    (∀ i, ContinuousOn (γ i) (Set.Icc 0 δ) ∧
      γ i 0 = p ∧
      (∀ t ∈ Set.Ioc 0 δ, γ i t ∈ M ∩ (P : Set (E n)) ∧ γ i t ≠ p) ∧
      HasDerivWithinAt (γ i) (w i) (Set.Ici 0) 0 ∧
      ‖w i‖ = 1) ∧
    Function.Injective w ∧
    ∃ r : ℝ, 0 < r ∧
      M ∩ (P : Set (E n)) ∩ Metric.ball p r ⊆ ⋃ i, γ i '' Set.Icc 0 δ

/-- A `C^∞` local arc decomposition whose unit initial velocities realize the full
unit tangent cone of `M ∩ P` at `p`. -/
def IsSmoothArcDecomp {n : ℕ} (M : Set (E n)) (p : E n)
    (P : AffineSubspace ℝ (E n)) (m : ℕ) (δ : ℝ)
    (γ : Fin m → ℝ → E n) (w : Fin m → E n) : Prop :=
  IsLocalArcDecomp M p P m δ γ w ∧
    (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (γ i) (Set.Icc 0 δ)) ∧
    Set.range w = unitTangentCone (M ∩ (P : Set (E n))) p

/-- The unit vectors `w : Fin m → E n` are equally spaced in angle inside the
two-dimensional direction `P.direction`. -/
def EquallySpacedInPlane {n : ℕ} (P : AffineSubspace ℝ (E n)) {m : ℕ}
    (w : Fin m → E n) : Prop :=
  ∃ (u₁ u₂ : E n) (θ₀ : ℝ) (e : Fin m ≃ Fin m),
    u₁ ∈ P.direction ∧ u₂ ∈ P.direction ∧
    ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ inner ℝ u₁ u₂ = 0 ∧
    ∀ j : Fin m,
      w (e j) = Real.cos (θ₀ + 2 * Real.pi * (j : ℝ) / (m : ℝ)) • u₁ +
        Real.sin (θ₀ + 2 * Real.pi * (j : ℝ) / (m : ℝ)) • u₂

/-- Property 1: every tangential intersection with a 2-plane (not locally contained
in `M`) is non-isolated at `p`. -/
def NonIsolatedProperty : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (M : Set (E n)), IsSmoothMinimalHypersurface M →
    ∀ (p : E n) (P : AffineSubspace ℝ (E n)),
      IsTangentTwoPlane M p P → ¬ LocallyContains M p P →
      NonIsolatedAt M p P

/-- Property 2: whenever `M ∩ P` admits a `C^∞` local arc decomposition realizing
its unit tangent cone, there are evenly many arcs meeting at equal angles. -/
def EqualAnglesProperty : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (M : Set (E n)), IsSmoothMinimalHypersurface M →
    ∀ (p : E n) (P : AffineSubspace ℝ (E n)),
      IsTangentTwoPlane M p P → ¬ LocallyContains M p P →
      ∀ (m : ℕ) (δ : ℝ) (γ : Fin m → ℝ → E n) (w : Fin m → E n),
        IsSmoothArcDecomp M p P m δ γ w →
        Even m ∧ EquallySpacedInPlane P w

/-- Property 3: whenever `M ∩ P` is non-isolated at `p` (and `P` is not locally
contained in `M`), it admits a local arc decomposition with pairwise distinct unit
tangent directions (nonzero angle between distinct branches). -/
def DistinctTangentsProperty : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (M : Set (E n)), IsSmoothMinimalHypersurface M →
    ∀ (p : E n) (P : AffineSubspace ℝ (E n)),
      IsTangentTwoPlane M p P → ¬ LocallyContains M p P →
      NonIsolatedAt M p P →
      ∃ (m : ℕ) (δ : ℝ) (γ : Fin m → ℝ → E n) (w : Fin m → E n),
        IsLocalArcDecomp M p P m δ γ w

theorem main :
    NonIsolatedProperty ∨ EqualAnglesProperty ∨ DistinctTangentsProperty := by
  sorry

end OMA.S_mo_447001
