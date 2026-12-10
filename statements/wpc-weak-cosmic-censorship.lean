import Mathlib

/-!
# Weak cosmic censorship conjecture

Source: https://en.wikipedia.org/wiki/Cosmic_censorship_hypothesis
Credit: @itsreiji

## The source

The Wikipedia article (CC BY-SA 4.0) states the weak conjecture as: the weak
cosmic censorship hypothesis asserts there can be no singularity visible from
future null infinity. In other words, singularities need to be hidden from an
observer at infinity by the event horizon of a black hole. Mathematically, the
conjecture states that, for generic initial data, the causal structure is such
that the maximal Cauchy development possesses a complete future null
infinity. (Penrose, 1969.) The article notes that genericity is needed:
Christodoulou exhibited naked singularities for non-generic spherically
symmetric scalar-field data.

## Formalization notes

Mathlib has no causality theory of Lorentzian manifolds: no spacetimes, causal
curves, Cauchy surfaces, event horizons, null infinity or Einstein equations.
Following the conventions of the merged statements in this repository
(`aist-compact-4d-shrinking-ricci-solitons.lean` for chart-level curvature,
`arxiv-2606.28689.lean` for the Minkowski model form), a spacetime is modelled
on `ℝ^4` with a metric matrix field `g`, and:

* `IsLorentzian`: signature `(-, +, +, +)`, expressed as the existence of an
  invertible coordinate change taking `g` to the Minkowski form at each point.
* `IsVacuum`: the Einstein vacuum equation `Ric = 0`, with the Ricci tensor
  computed from the Christoffel symbols in coordinates (the convention of the
  Ricci-soliton statement).
* `IsAsymptoticallyFlat`: the metric differs from Minkowski by `O(1/r)` with
  first derivatives `O(1/r^2)` (the leading ADM falloff conditions; the mass
  aspect is not needed for the causal structure).
* `IsGloballyHyperbolic`: existence of a Cauchy time function, a smooth
  function strictly increasing along every future-directed causal curve and
  taking every real value on it (each level set is crossed exactly once).
* `IncompleteFutureNullInfinity`: some future-directed null geodesic escaping
  to spatial infinity cannot be extended past a finite affine parameter
  (`S`); `CompleteFutureNullInfinity` is its negation, the standard reading of
  the article's complete future null infinity.
* Genericity: the set of bad metrics is meagre (a countable union of nowhere
  dense sets) in the function space with the product topology; this is the
  standard topological reading of generic and matches the article's remark
  that the known counterexamples are non-generic.

`main` states: the set of asymptotically flat vacuum globally hyperbolic
spacetimes (the maximal Cauchy developments of asymptotically flat vacuum
initial data) whose future null infinity is incomplete is meagre.
-/

namespace OMA.S_wpc_weak_cosmic_censorship

noncomputable section

/-- The spacetime model: four real coordinates. -/
abbrev M4 := Fin 4 → ℝ

/-- The Minkowski metric, signature `(-, +, +, +)`. -/
def eta (i j : Fin 4) : ℝ := if i = j then (if i = 0 then -1 else 1) else 0

/-- The `i`-th coordinate basis vector. -/
def basisVec (i : Fin 4) : M4 := fun k => if k = i then 1 else 0

/-- Pairing of two vectors at a point with a metric field. -/
def gPair (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) (y : M4) (u v : M4) : ℝ :=
  ∑ i, ∑ j, g y i j * u i * v j

/-- Directional derivative of a scalar field along coordinate `i`. -/
def pderiv (f : M4 → ℝ) (i : Fin 4) (y : M4) : ℝ := fderiv ℝ f y (basisVec i)

/-- The metric field is smooth. -/
def IsSmoothMetric (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ i j, ContDiff ℝ ⊤ (fun y => g y i j)

/-- The metric field is symmetric and nondegenerate everywhere. -/
def IsSymmetricNondegenerate (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ y, (∀ i j, g y i j = g y j i) ∧ (g y).det ≠ 0

/-- Lorentzian signature `(-, +, +, +)`: at every point some invertible change
of coordinates brings the metric to the Minkowski form. -/
def IsLorentzian (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ y, ∃ L : Matrix (Fin 4) (Fin 4) ℝ, L.det ≠ 0 ∧
    ∀ i j, (Matrix.transpose L * g y * L) i j = eta i j

/-- Time orientation: the coordinate vector `e_0` is future-directed timelike. -/
def IsTimeOriented (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ y, gPair g y (basisVec 0) (basisVec 0) < 0

/-- Inverse metric at a point. -/
def invG (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) (y : M4) : Matrix (Fin 4) (Fin 4) ℝ :=
  (g y)⁻¹

/-- Christoffel symbols of the metric field in the given coordinates. -/
def christoffel (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) (k i j : Fin 4) (y : M4) : ℝ :=
  (1 / 2) * ∑ l : Fin 4, invG g y k l *
    (pderiv (fun z => g z j l) i y + pderiv (fun z => g z i l) j y -
      pderiv (fun z => g z i j) l y)

/-- Ricci curvature in coordinates. -/
def ricci (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) (j k : Fin 4) (y : M4) : ℝ :=
  ∑ i : Fin 4,
    (pderiv (fun z => christoffel g i j k z) i y -
      pderiv (fun z => christoffel g i i k z) j y +
      ∑ m : Fin 4,
        (christoffel g i i m y * christoffel g m j k y -
          christoffel g i j m y * christoffel g m i k y))

/-- The vacuum Einstein equation: the metric is Ricci flat. -/
def IsVacuum (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ y j k, ricci g j k y = 0

/-- Asymptotic flatness: the metric differs from Minkowski by `O(1/r)` and its
first derivatives by `O(1/r^2)` at spatial infinity (ADM falloff). -/
def IsAsymptoticallyFlat (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ R C : ℝ, 0 ≤ R ∧ 0 ≤ C ∧ ∀ y : M4, R ≤ ‖y‖ → ∀ i j,
    |g y i j - eta i j| ≤ C / ‖y‖ ∧
    ∀ k : Fin 4, |pderiv (fun z => g z i j) k y| ≤ C / ‖y‖ ^ 2

/-- A future-directed causal curve segment on `[0, T]`: differentiable, with
timelike-or-null tangent and positive time component (future direction in the
chart, consistent with the time orientation). -/
def IsCausalCurve (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) (γ : ℝ → M4) (T : ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, HasDerivAt γ (deriv γ t) t) ∧
  ∀ t ∈ Set.Ioo 0 T,
    gPair g (γ t) (deriv γ t) (deriv γ t) ≤ 0 ∧ 0 < deriv γ t 0

/-- The curve escapes to spatial infinity. -/
def EscapesToInfinity (γ : ℝ → M4) : Prop :=
  ∀ N : ℝ, ∃ T : ℝ, ∀ t, T ≤ t → N ≤ ‖γ t‖

/-- A null geodesic segment on `[0, S]`: differentiable with null tangent and
satisfying the geodesic equation in coordinates. -/
def IsNullGeodesicOn (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) (γ : ℝ → M4) (S : ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 S, HasDerivAt γ (deriv γ t) t) ∧
  (∀ t ∈ Set.Icc 0 S, gPair g (γ t) (deriv γ t) (deriv γ t) = 0) ∧
  (∀ t ∈ Set.Icc 0 S, ∀ k : Fin 4,
    HasDerivAt (fun s => deriv γ s k)
      (-∑ i, ∑ j, christoffel g k i j (γ t) * deriv γ t i * deriv γ t j) t)

/-- Incomplete future null infinity: some future-directed null geodesic
escaping to spatial infinity cannot be extended past a finite affine parameter
`S`. -/
def IncompleteFutureNullInfinity (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ (γ : ℝ → M4) (S : ℝ), 0 < S ∧ IsNullGeodesicOn g γ S ∧
    (∀ t ∈ Set.Ioo 0 S, 0 < deriv γ t 0) ∧
    (∀ N : ℝ, ∃ t ∈ Set.Ioo 0 S, N ≤ ‖γ t‖) ∧
    ¬ ∃ (γ' : ℝ → M4) (S' : ℝ), S < S' ∧ IsNullGeodesicOn g γ' S' ∧
      (∀ t ∈ Set.Icc 0 S, γ' t = γ t) ∧ (∀ t ∈ Set.Icc 0 S, deriv γ' t = deriv γ t)

/-- Future null infinity is complete: no future-directed null geodesic reaches
spatial infinity with finite affine parameter. -/
def CompleteFutureNullInfinity (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ¬ IncompleteFutureNullInfinity g

/-- A Cauchy time function: a smooth function strictly increasing along every
future-directed causal curve and taking every real value on it (each level set
is a Cauchy surface, crossed exactly once). -/
def IsCauchyTimeFunction (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) (T : M4 → ℝ) : Prop :=
  ContDiff ℝ ⊤ T ∧
  ∀ (γ : ℝ → M4), (∀ t, HasDerivAt γ (deriv γ t) t) →
    (∀ t, gPair g (γ t) (deriv γ t) (deriv γ t) ≤ 0 ∧ 0 < deriv γ t 0) →
    StrictMono (fun t => T (γ t)) ∧ Set.range (fun t => T (γ t)) = Set.univ

/-- Global hyperbolicity: the spacetime admits a Cauchy time function. -/
def IsGloballyHyperbolic (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ T : M4 → ℝ, IsCauchyTimeFunction g T

/-- A regular asymptotically flat vacuum development: a smooth, symmetric,
nondegenerate, Lorentzian, time-oriented, Ricci-flat, asymptotically flat and
globally hyperbolic metric (the data describing a maximal Cauchy development). -/
def IsAsymptoticallyFlatVacuumSpacetime (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  IsSmoothMetric g ∧ IsSymmetricNondegenerate g ∧ IsLorentzian g ∧ IsTimeOriented g ∧
    IsVacuum g ∧ IsAsymptoticallyFlat g ∧ IsGloballyHyperbolic g

/-- A nowhere dense set: its closure has empty interior. -/
def IsNowhereDenseSet (s : Set (M4 → Matrix (Fin 4) (Fin 4) ℝ)) : Prop :=
  interior (closure s) = ∅

/-- A meagre set: a countable union of nowhere dense sets (the topological
reading of negligible, complement of generic). -/
def IsMeagreSet (s : Set (M4 → Matrix (Fin 4) (Fin 4) ℝ)) : Prop :=
  ∃ f : ℕ → Set (M4 → Matrix (Fin 4) (Fin 4) ℝ),
    s ⊆ ⋃ n, f n ∧ ∀ n, IsNowhereDenseSet (f n)

/-- Weak cosmic censorship: for generic asymptotically flat vacuum initial data,
the maximal Cauchy development has complete future null infinity. Expressed on
developments: the asymptotically flat vacuum globally hyperbolic spacetimes
with incomplete future null infinity form a meagre set. -/
theorem main :
    IsMeagreSet
      {g | IsAsymptoticallyFlatVacuumSpacetime g ∧ ¬ CompleteFutureNullInfinity g} := by
  sorry

end

end OMA.S_wpc_weak_cosmic_censorship
