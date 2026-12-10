import Mathlib

/-!
# Strong cosmic censorship conjecture (Christodoulou's formulation)

Source: https://en.wikipedia.org/wiki/Cosmic_censorship_hypothesis
Credit: @itsreiji

The strong cosmic censorship hypothesis asserts that, generically, general
relativity is a deterministic theory: the classical fate of every observer is
predictable from initial data. Mathematically, the maximal Cauchy development
of generic compact or asymptotically flat initial data is not locally extensible
as a regular Lorentzian manifold. Christodoulou's formulation fixes the
regularity of "regular": the extension is ruled out as a Lorentzian manifold
whose metric has locally square-integrable Christoffel symbols (the metric is
locally in H^2). In the strongest reading (a continuous, i.e. C^0, Lorentzian
manifold) the conjecture is false: Dafermos and Luk (2017) showed that the Kerr
Cauchy horizon is C^0-stable.

`main` states the version expected to be true: for generic vacuum initial data
that are compact or asymptotically flat, the maximal globally hyperbolic
development is not extendible as a Lorentzian manifold of the same dimension
with a regular (at least C^2) metric.

Reading choices (the source is a physics conjecture in prose):
* Spacetimes are smooth, Hausdorff, second-countable manifolds without boundary,
  modeled on `EuclideanSpace ℝ (Fin n)` (`IsSpacetime`). The Lorentzian metric is
  a field of symmetric bilinear forms on the tangent spaces, of signature
  `(1, n-1)` (one timelike and `n-1` spacelike directions), with a time
  orientation and nondegenerate; its regularity is a parameter
  (`MetricField r`), so the smooth, C^2 and continuous classes are the same
  definition at `r = ∞`, `r = 2` and `r = 0`.
* Causal curves are continuous paths whose velocity is timelike or null
  (`IsCausalCurve`). A set is acausal when no causal curve meets it twice
  (`IsAcausal`). A Cauchy surface is a set acausal together with its complement
  (`IsCauchySurface`), so its domain of dependence is the whole spacetime;
  global hyperbolicity is having one (`IsGloballyHyperbolic`).
* Extendibility (`IsExtendible`) is the existence of a strictly larger spacetime
  of the same dimension, containing `M` as an open subset through a smooth open
  embedding, with a metric pulling back to `g`. Inextendibility is its negation,
  so `main` also says the development is globally hyperbolic and has no proper
  C^2 extension: it is maximal.
* The initial-data space is not modeled: Mathlib has no vacuum Einstein
  initial-value formulation, so `Formulation` bundles a data type with
  predicates for the vacuum Einstein equations and for being asymptotically
  flat or compact, a genericity predicate, and the maximal development of each
  data set as a spacetime with a Lorentzian metric; `main` quantifies over
  every such formulation.
* The C^0 reading ("very strong cosmic censorship", disproved) is the same
  statement with a merely continuous metric (`IsInextendibleC0`); the H^2
  reading of Christodoulou needs Sobolev spaces for Lorentzian metrics,
  which Mathlib does not have, so `main` states the C^2 reading.
-/

open Bundle Set
open scoped Manifold ContDiff

namespace OMA.S_wpc_strong_cosmic_censorship

/-- A smooth manifold without boundary: the model with corners of `ℝ^n` has no
boundary. -/
def Boundaryless (n : ℕ) : Prop := (𝓡 n).Boundaryless

/-- A spacetime is a smooth manifold without boundary, Hausdorff and
second-countable, of positive dimension. -/
def IsSpacetime (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] : Prop :=
  Boundaryless n ∧ T2Space M ∧ SecondCountableTopology M ∧ 0 < n


/-- A bilinear form on the tangent space at `x`, as a continuous bilinear map. -/
abbrev MetricValue {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) :=
  TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ

/-- A Lorentzian metric of regularity `r`: a field of symmetric bilinear forms on the
tangent spaces, smooth as a section of the bundle of bilinear forms up to order `r`,
of signature `(1, n-1)`, with a time orientation and nondegenerate. The signature
says that some basis of the tangent space makes the form
`-v₀w₀ + v₁w₁ + … + vₙ₋₁wₙ₋₁`; the time orientation says that some vector is
future timelike with `g(v, v) < 0`; nondegeneracy says that a vector pairing to
zero with every vector is zero. -/
structure MetricField (r : WithTop ℕ∞) (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] where
  form : (x : M) → MetricValue (n := n) x
  smooth : ContMDiff (𝓡 n)
    (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) r
    (fun x ↦ Bundle.TotalSpace.mk'
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x (form x))
  symmetric (x : M) (v w : TangentSpace (𝓡 n) x) : form x v w = form x w v
  signature (x : M) : ∃ e : TangentSpace (𝓡 n) x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
    ∀ v w, form x v w =
      ∑ i : Fin n, (if i.val = 0 then (-1 : ℝ) else 1) * e v i * e w i
  timeOriented (x : M) : ∃ v : TangentSpace (𝓡 n) x, form x v v < 0
  nondegenerate (x : M) (v : TangentSpace (𝓡 n) x) :
    (∀ w, form x v w = 0) → v = 0

/-- A smooth Lorentzian metric (regularity `∞`). -/
abbrev LorentzMetric (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :=
  MetricField ∞ n M

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- A curve is causal when its velocity is timelike or null (nonpositive
`g`-square) everywhere in the open interval: `c : ℝ → M` is a continuous path
whose velocity at `t` is the manifold derivative `mfderiv` of `c` applied to the
unit time vector `1` of `TangentSpace 𝓘(ℝ,ℝ) t = ℝ`. -/
def IsCausalCurve (g : LorentzMetric n M) (c : ℝ → M) : Prop :=
  ContinuousOn c (Icc 0 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) c t ∧
      g.form (c t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c t 1) ≤ 0

/-- `A` is acausal: no two distinct interior points of `A` are joined by a
causal curve. -/
def IsAcausal (g : LorentzMetric n M) (A : Set M) : Prop :=
  ∀ c : ℝ → M, IsCausalCurve g c →
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, s < t →
      c s ∈ A → c t ∈ A → c s ≠ c t

/-- `S` is a Cauchy surface for `g`: a set such that `S` and its complement
`M \ S` are acausal (every causal curve meets `S` exactly once, so `S` is an
acausal slice whose domain of dependence is all of `M`). Global hyperbolicity
is the existence of such an `S`. -/
def IsCauchySurface (g : LorentzMetric n M) (S : Set M) : Prop :=
  IsAcausal g S ∧ IsAcausal g Sᶜ

/-- The spacetime is globally hyperbolic: it has a Cauchy surface. -/
def IsGloballyHyperbolic (g : LorentzMetric n M) : Prop :=
  ∃ S : Set M, IsCauchySurface g S

/-- `(M, g)` is extendible by a metric of regularity `r` as a Lorentzian manifold
of the same dimension: there is a spacetime `N` (same typeclass data, Hausdorff,
second-countable, without boundary) that contains `M` as an open subset (via a
smooth open embedding `e`) and is strictly bigger, with a metric `h` of
regularity `r` that pulls back to `g` on `M`:
`h (e x) (de v) (de w) = g x v w` for all tangent vectors `v, w` at `x`. -/
def IsExtendibleAt (r : WithTop ℕ∞) (g : LorentzMetric n M) : Prop :=
  ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
    (_ : IsManifold (𝓡 n) ∞ N) (_ : T2Space N) (_ : SecondCountableTopology N)
    (_ : (𝓡 n).Boundaryless)
    (e : M → N) (_ : Topology.IsOpenEmbedding e) (_ : ContMDiff (𝓡 n) (𝓡 n) ∞ e)
    (h : MetricField r n N),
    (∃ y : N, y ∉ Set.range e) ∧
    ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
      h.form (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) =
        g.form x v w

/-- `(M, g)` is extendible with a smooth metric. -/
def IsExtendible (g : LorentzMetric n M) : Prop := IsExtendibleAt ∞ g

/-- `(M, g)` is inextendible as a C^2 Lorentzian manifold: no strictly larger
spacetime of the same dimension extends it with a C^2 (twice continuously
differentiable) metric. This is the "not locally extensible as a regular
Lorentzian manifold" of the source, at regularity C^2. -/
def IsInextendibleC2 (g : LorentzMetric n M) : Prop := ¬ IsExtendibleAt 2 g

/-- `(M, g)` is inextendible as a C^0 Lorentzian manifold: no strictly larger
spacetime of the same dimension extends it with a continuous metric. This is
"very strong cosmic censorship", which Dafermos and Luk (2017) disproved for
the Kerr Cauchy horizon. -/
def IsInextendibleC0 (g : LorentzMetric n M) : Prop := ¬ IsExtendibleAt 0 g

/-- `(M, g)` is inextendible as a Lorentzian manifold of the same regularity
(smooth): no strictly larger spacetime of the same dimension extends it. -/
def IsInextendible (g : LorentzMetric n M) : Prop := ¬ IsExtendible g

/-- A formulation of the conjecture: a type of initial-data sets with predicates
for the vacuum Einstein equations and for being asymptotically flat or compact,
a genericity predicate, and the maximal Cauchy development of each data set. A
development is a spacetime (a type with its topology, Hausdorff, second-countable,
without boundary, smooth structure and dimension) together with a Lorentzian
metric on it. Mathlib has no initial-value formulation of general relativity, so
the Einstein equations are predicates on the data rather than equations. -/
structure Formulation (n : ℕ) where
  Data : Type
  IsVacuum : Data → Prop
  IsAsymptoticallyFlat : Data → Prop
  IsCompactData : Data → Prop
  Generic : Data → Prop
  Spacetime : Data → Type
  topology : ∀ d, TopologicalSpace (Spacetime d)
  t2 : ∀ d, T2Space (Spacetime d)
  secondCountable : ∀ d, SecondCountableTopology (Spacetime d)
  charted : ∀ d, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Spacetime d)
  manifold : ∀ d, IsManifold (𝓡 n) ∞ (Spacetime d)
  boundaryless : ∀ d : Data, (𝓡 n).Boundaryless
  metric : ∀ d, LorentzMetric n (Spacetime d)

/-- **Strong cosmic censorship (Christodoulou's formulation).** For generic
vacuum initial data that are compact or asymptotically flat, the maximal
globally hyperbolic development is not extendible as a Lorentzian manifold
of the same dimension with a regular (at least C^2) metric. `F` packages the
data space, the vacuum and asymptotic-flatness predicates, genericity and the
maximal development (see `Formulation`). Each development is a spacetime with a
Lorentzian metric which is globally hyperbolic and C^2-inextendible, and
the statement is that every generic vacuum data set which is compact or
asymptotically flat has such a development. -/
theorem main :
    ∀ (n : ℕ) (F : Formulation n),
      ∀ d : F.Data, F.Generic d → F.IsVacuum d →
        (F.IsAsymptoticallyFlat d ∨ F.IsCompactData d) →
        letI := F.topology d
        letI := F.charted d
        letI := F.manifold d
        IsGloballyHyperbolic (F.metric d) ∧ IsInextendibleC2 (F.metric d) := by
  sorry

end OMA.S_wpc_strong_cosmic_censorship
