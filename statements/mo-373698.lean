import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Does there exists a complete Kaehler metric with positive scalar curvature
# on certain strongly pseudoconvex manifolds?

Source: https://mathoverflow.net/questions/373698
-/

namespace OMA.S_mo_373698

universe u

/-- Standard complex coordinate space `ℂⁿ`. -/
abbrev Cn (n : ℕ) : Type := Fin n → ℂ

/-- Smoothness order `∞` (`C^∞`, as opposed to real-analytic `ω`). -/
def smoothOrder : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Real directional derivative of `f : ℂⁿ → ℂ` at `z` in direction `v`. -/
noncomputable def realDirDeriv {n : ℕ} (f : Cn n → ℂ) (z v : Cn n) : ℂ :=
  deriv (fun t : ℝ => f (z + (t : ℂ) • v)) 0

/-- Wirtinger holomorphic partial derivative `∂f / ∂z_j`. -/
noncomputable def delDeriv {n : ℕ} (f : Cn n → ℂ) (z : Cn n) (j : Fin n) : ℂ :=
  (2 : ℂ)⁻¹ *
    (realDirDeriv f z (Pi.single j 1) - Complex.I * realDirDeriv f z (Pi.single j Complex.I))

/-- Wirtinger antiholomorphic partial derivative `∂f / ∂z̄_j`. -/
noncomputable def dbarDeriv {n : ℕ} (f : Cn n → ℂ) (z : Cn n) (j : Fin n) : ℂ :=
  (2 : ℂ)⁻¹ *
    (realDirDeriv f z (Pi.single j 1) + Complex.I * realDirDeriv f z (Pi.single j Complex.I))

/-- Mixed complex Hessian (Levi-form) entry `∂²f / (∂z_j ∂z̄_k)`. -/
noncomputable def ddbar {n : ℕ} (f : Cn n → ℂ) (z : Cn n) (j k : Fin n) : ℂ :=
  delDeriv (fun w => dbarDeriv f w k) z j

/-- A complex `n × n` matrix `H = (H_{j k̄})` is Hermitian and strictly positive definite. -/
def IsHermitianPosDef {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  H.IsHermitian ∧
    ∀ v : Cn n, v ≠ 0 → 0 < (∑ j : Fin n, ∑ k : Fin n, v j * H j k * star (v k)).re

/-- A holomorphic atlas of complex dimension `n` on a topological space `X`. -/
structure ComplexAtlas (n : ℕ) (X : Type u) [TopologicalSpace X] where
  ι : Type u
  chart : ι → OpenPartialHomeomorph X (Cn n)
  covers : ∀ x : X, ∃ i : ι, x ∈ (chart i).source
  holomorphic_transition : ∀ i j : ι,
    DifferentiableOn ℂ ((chart j) ∘ (chart i).symm)
      ((chart i).target ∩ (chart i).symm ⁻¹' (chart j).source)

/-- The `k`-th standard affine open `{[v] ∈ ℂℙ^N | v_k ≠ 0}` of complex projective `N`-space. -/
def cpStdOpen (N : ℕ) (k : Fin (N + 1)) : Set (Projectivization ℂ (Fin (N + 1) → ℂ)) :=
  {p | p.rep k ≠ 0}

/-- Inhomogeneous coordinates `j ↦ v_{succAbove k j} / v_k` on the `k`-th standard chart of
`ℂℙ^N` (independent of homogeneous representative). -/
noncomputable def cpStdChart (N : ℕ) (k : Fin (N + 1))
    (p : Projectivization ℂ (Fin (N + 1) → ℂ)) : Cn N :=
  fun j => p.rep (k.succAbove j) / p.rep k

/-- `(X, A)` is a (connected) complex projective manifold: a compact, connected, Hausdorff,
second-countable complex `n`-manifold admitting an injective holomorphic immersion into `ℂℙ^N`
for some `N`. -/
def IsProjectiveManifold {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧ CompactSpace X ∧ ConnectedSpace X ∧
    ∃ (N : ℕ) (emb : X → Projectivization ℂ (Fin (N + 1) → ℂ)),
      Function.Injective emb ∧
      (∀ k : Fin (N + 1), IsOpen (emb ⁻¹' cpStdOpen N k)) ∧
      (∀ (k : Fin (N + 1)) (i : A.ι),
        DifferentiableOn ℂ (cpStdChart N k ∘ emb ∘ (A.chart i).symm)
          ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (emb ⁻¹' cpStdOpen N k)) ∧
        ∀ z ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (emb ⁻¹' cpStdOpen N k),
          Function.Injective (fderiv ℂ (cpStdChart N k ∘ emb ∘ (A.chart i).symm) z))

/-- A holomorphic line bundle on `(X, A)`, given by an open trivializing cover `(V_a)` and a
holomorphic `ℂˣ`-valued transition cocycle `g_{ab}` (with frame change `e_b = g_{ab} e_a`). -/
structure HolomorphicLineBundle {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) where
  κ : Type u
  trivOpen : κ → Set X
  isOpen_triv : ∀ a : κ, IsOpen (trivOpen a)
  covers : ∀ x : X, ∃ a : κ, x ∈ trivOpen a
  trans : κ → κ → X → ℂ
  trans_ne_zero : ∀ a b x, x ∈ trivOpen a ∩ trivOpen b → trans a b x ≠ 0
  trans_self : ∀ a x, x ∈ trivOpen a → trans a a x = 1
  trans_cocycle : ∀ a b c x, x ∈ trivOpen a ∩ trivOpen b ∩ trivOpen c →
    trans a c x = trans a b x * trans b c x
  trans_holomorphic : ∀ a b i,
    DifferentiableOn ℂ (trans a b ∘ (A.chart i).symm)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (trivOpen a ∩ trivOpen b))

/-- A smooth Hermitian metric `h` on a holomorphic line bundle `L`, represented in each local
holomorphic frame `e_a` by the smooth positive function `weight a x = |e_a(x)|_h²`. -/
structure SmoothHermitianMetric {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (L : HolomorphicLineBundle A) where
  weight : L.κ → X → ℝ
  weight_pos : ∀ a x, x ∈ L.trivOpen a → 0 < weight a x
  weight_compat : ∀ a b x, x ∈ L.trivOpen a ∩ L.trivOpen b →
    weight b x = ‖L.trans a b x‖ ^ 2 * weight a x
  weight_smooth : ∀ a i,
    ContDiffOn ℝ smoothOrder (weight a ∘ (A.chart i).symm)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' L.trivOpen a)

/-- The Chern curvature form `√(-1) Θ_h = -√(-1) ∂∂̄ log h_a` of `(L, h)` is a strictly positive
`(1, 1)`-form everywhere on `X`. -/
def HasPositiveCurvature {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (L : HolomorphicLineBundle A)
    (h : SmoothHermitianMetric A L) : Prop :=
  ∀ (a : L.κ) (i : A.ι) (x : X), x ∈ (A.chart i).source ∩ L.trivOpen a →
    IsHermitianPosDef (fun j k =>
      -ddbar (fun z => (Real.log (h.weight a ((A.chart i).symm z)) : ℂ)) (A.chart i x) j k)

/-- A global holomorphic section `s = s_a e_a` of `L` (`s_a = g_{ab} s_b` on overlaps). -/
structure HolomorphicSection {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (L : HolomorphicLineBundle A) where
  coeff : L.κ → X → ℂ
  coeff_compat : ∀ a b x, x ∈ L.trivOpen a ∩ L.trivOpen b →
    coeff a x = L.trans a b x * coeff b x
  coeff_holomorphic : ∀ a i,
    DifferentiableOn ℂ (coeff a ∘ (A.chart i).symm)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' L.trivOpen a)

/-- Pointwise Hermitian norm `|s(x)|_h = √(|s_a(x)|² h_a(x))` of a holomorphic section `s`
(independent of the choice of trivialization `a` containing `x`). -/
noncomputable def sectionNorm {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (L : HolomorphicLineBundle A)
    (h : SmoothHermitianMetric A L) (s : HolomorphicSection A L) (x : X) : ℝ :=
  let a := Classical.choose (L.covers x)
  Real.sqrt (‖s.coeff a x‖ ^ 2 * h.weight a x)

/-- The divisor `div(s)` is a (reduced) smooth complex hypersurface of `X`: at every zero `x`
of `s`, the local holomorphic defining function `s_a` has nonzero complex differential. -/
def HasSmoothDivisor {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (L : HolomorphicLineBundle A)
    (s : HolomorphicSection A L) : Prop :=
  ∀ (a : L.κ) (i : A.ι) (x : X), x ∈ (A.chart i).source ∩ L.trivOpen a →
    s.coeff a x = 0 → fderiv ℂ (s.coeff a ∘ (A.chart i).symm) (A.chart i x) ≠ 0

/-- The open superlevel domain `X_c = {x ∈ X | |s(x)|_h > c}`. -/
def superlevelSet {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (L : HolomorphicLineBundle A)
    (h : SmoothHermitianMetric A L) (s : HolomorphicSection A L) (c : ℝ) : Set X :=
  {x : X | c < sectionNorm A L h s x}

/-- A smooth Kähler metric `g = (g_{j k̄})` on an open subset `U ⊆ X`: a smooth Hermitian
positive-definite tensor transforming by the holomorphic Jacobian on chart overlaps and whose
fundamental `(1, 1)`-form `ω = √(-1) ∑ g_{j k̄} dz_j ∧ dz̄_k` is `d`-closed
(`∂g_{j k̄}/∂z_l = ∂g_{l k̄}/∂z_j`). -/
structure KaehlerMetric {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (U : Set X) where
  mat : A.ι → Cn n → Matrix (Fin n) (Fin n) ℂ
  smooth : ∀ (i : A.ι) (j k : Fin n),
    ContDiffOn ℝ smoothOrder (fun z => mat i z j k)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' U)
  posDef : ∀ (i : A.ι) (x : X), x ∈ (A.chart i).source ∩ U →
    IsHermitianPosDef (mat i (A.chart i x))
  compat : ∀ (i i' : A.ι) (x : X),
    x ∈ (A.chart i).source ∩ (A.chart i').source ∩ U →
    ∀ j k : Fin n,
      mat i (A.chart i x) j k =
        ∑ p : Fin n, ∑ q : Fin n,
          delDeriv (fun z => A.chart i' ((A.chart i).symm z) p) (A.chart i x) j *
            mat i' (A.chart i' x) p q *
            star (delDeriv (fun z => A.chart i' ((A.chart i).symm z) q) (A.chart i x) k)
  kaehler : ∀ (i : A.ι) (x : X), x ∈ (A.chart i).source ∩ U →
    ∀ j k l : Fin n,
      delDeriv (fun z => mat i z j k) (A.chart i x) l =
        delDeriv (fun z => mat i z l k) (A.chart i x) j

/-- A piecewise-`C¹` curve `γ : [0, 1] → U` from `x` to `y`. -/
def IsPiecewiseC1Curve {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (U : Set X) (γ : ℝ → X) (x y : X) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U) ∧
    γ 0 = x ∧ γ 1 = y ∧
    ∃ (m : ℕ) (pts : Fin (m + 1) → ℝ),
      pts 0 = 0 ∧ pts (Fin.last m) = 1 ∧ StrictMono pts ∧
      ∀ (s : Fin m) (t : ℝ), t ∈ Set.Icc (pts s.castSucc) (pts s.succ) →
        ∀ i : A.ι, γ t ∈ (A.chart i).source →
          ContDiffWithinAt ℝ 1 ((A.chart i) ∘ γ) (Set.Icc (pts s.castSucc) (pts s.succ)) t

/-- Instantaneous Riemannian speed of `γ` at `t` for `ds² = 2 Re ∑ g_{j k̄} dz_j ⊗ dz̄_k`. -/
noncomputable def curveSpeed {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (U : Set X) (g : KaehlerMetric A U) (γ : ℝ → X) (t : ℝ) : ℝ :=
  let i := Classical.choose (A.covers (γ t))
  let v := deriv ((A.chart i) ∘ γ) t
  Real.sqrt (2 * (∑ j : Fin n, ∑ k : Fin n,
    v j * g.mat i (A.chart i (γ t)) j k * star (v k)).re)

/-- Riemannian length of a curve `γ : [0, 1] → U`. -/
noncomputable def curveLength {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (U : Set X) (g : KaehlerMetric A U) (γ : ℝ → X) : ℝ :=
  ∫ t in (0 : ℝ)..1, curveSpeed A U g γ t

/-- Two points of `U` lie in the same piecewise-`C¹` path component of `U`. -/
def SameComponent {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (U : Set X) (x y : X) : Prop :=
  ∃ γ : ℝ → X, IsPiecewiseC1Curve A U γ x y

/-- Riemannian distance between points in the same component of `(U, g)`. -/
noncomputable def riemannDist {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (U : Set X) (g : KaehlerMetric A U) (x y : X) : ℝ :=
  sInf {d : ℝ | ∃ γ : ℝ → X, IsPiecewiseC1Curve A U γ x y ∧ d = curveLength A U g γ}

/-- `g` is a complete Kähler metric on `U`: every connected component of `U` is complete with
respect to the induced Riemannian distance. -/
def IsCompleteKaehler {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (U : Set X) (g : KaehlerMetric A U) : Prop :=
  ∀ seq : ℕ → X,
    (∀ m : ℕ, seq m ∈ U) →
    (∀ m k : ℕ, SameComponent A U (seq m) (seq k)) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, riemannDist A U g (seq m) (seq k) < ε) →
    ∃ y ∈ U, (∀ m : ℕ, SameComponent A U (seq m) y) ∧
      Filter.Tendsto (fun m => riemannDist A U g (seq m) y) Filter.atTop (nhds 0)

/-- Local Kähler Ricci tensor `R_{j k̄} = -∂² log det(g) / (∂z_j ∂z̄_k)`. -/
noncomputable def ricciTensor {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (U : Set X) (g : KaehlerMetric A U)
    (i : A.ι) (z : Cn n) (j k : Fin n) : ℂ :=
  -ddbar (fun w => (Real.log ((g.mat i w).det.re) : ℂ)) z j k

/-- Kähler scalar curvature `S_g(x) = ∑_{j, k} g^{j k̄} R_{j k̄}` (half the Riemannian scalar
curvature, independent of holomorphic chart). -/
noncomputable def scalarCurvature {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (U : Set X) (g : KaehlerMetric A U) (x : X) : ℝ :=
  let i := Classical.choose (A.covers x)
  let z := A.chart i x
  (∑ j : Fin n, ∑ k : Fin n, (g.mat i z)⁻¹ k j * ricciTensor A U g i z j k).re

/-- A Kähler metric `g` on `U` has quasi-positive scalar curvature if its scalar curvature is
nonnegative everywhere on `U` and strictly positive at some point of `U`. -/
def HasQuasiPositiveScalarCurvature {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n X) (U : Set X) (g : KaehlerMetric A U) : Prop :=
  (∀ x ∈ U, 0 ≤ scalarCurvature A U g x) ∧ (∃ x ∈ U, 0 < scalarCurvature A U g x)

/-- For every complex projective manifold `X`, every holomorphic line bundle `(L, h)` on `X`
with smooth Hermitian metric of strictly positive curvature `√(-1) Θ_h`, every holomorphic
section `s` of `L` whose divisor `div(s)` is a smooth hypersurface, and every `c > 0` for which
`X_c = {x ∈ X | |s(x)|_h > c}` is nonempty, does `X_c` admit a complete Kähler metric with
quasi-positive scalar curvature? -/
theorem main :
    ∀ (n : ℕ), 0 < n →
      ∀ (X : Type u) [TopologicalSpace X] (A : ComplexAtlas n X),
        IsProjectiveManifold A →
        ∀ (L : HolomorphicLineBundle A) (h : SmoothHermitianMetric A L),
          HasPositiveCurvature A L h →
          ∀ (s : HolomorphicSection A L),
            HasSmoothDivisor A L s →
            ∀ c : ℝ, 0 < c → (superlevelSet A L h s c).Nonempty →
              ∃ g : KaehlerMetric A (superlevelSet A L h s c),
                IsCompleteKaehler A (superlevelSet A L h s c) g ∧
                HasQuasiPositiveScalarCurvature A (superlevelSet A L h s c) g := by
  sorry

end OMA.S_mo_373698
