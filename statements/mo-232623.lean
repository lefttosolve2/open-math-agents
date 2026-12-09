import Mathlib

/-!
# Do Kähler realizations of symplectic manifolds exist?

Source: https://mathoverflow.net/questions/232623
Credit: @SirMacke

Question: if `(S, ω)` is a smooth (not necessarily analytic) symplectic manifold, does there
exist a Kähler manifold `K` and a surjective Poisson submersion `π : K → S`?

Conventions.
* Mathlib has no differential forms on manifolds yet, so a (real) 2-form on a manifold `M`
  modelled on `E` is a family `ω x : E [⋀^Fin 2]→L[ℝ] ℝ`, read in the coordinates of
  `chartAt x` (Mathlib's convention for `TangentSpace I x = E`). Smoothness and closedness are
  tested on its local expression in every chart (`localForm`), using `extDeriv` on `E`.
* `S` is a smooth (`C^∞`) Hausdorff, second countable real manifold of dimension `d`.
* `K` is a complex manifold (holomorphic transition maps) modelled on `ℂ^m`, Hausdorff and
  second countable. Its complex structure `J` is multiplication by `i` in holomorphic
  coordinates (chart independent). A Kähler form is a smooth closed real 2-form `ωK` with
  `ωK (J v, J w) = ωK (v, w)` and `ωK (v, J v) > 0` for `v ≠ 0`.
* The source writes "(almost-)Kähler". We state the Kähler version: with "almost-Kähler" the
  question is trivial (every symplectic manifold carries a compatible almost complex
  structure, so `K = S`, `π = id` works).
* `π` is smooth, surjective, a submersion (`mfderiv` surjective everywhere) and Poisson:
  for every covector `α` at `π x`, the Hamiltonian vector `v` of `α ∘ dπ` for `ωK`
  (`ωK (v, ·) = α ∘ dπ`) is mapped by `dπ` to the Hamiltonian vector of `α` for `ω`
  (`ω (dπ v, ·) = α`). This is `π_* Π_K = Π_S` for the Poisson bivectors `Π = ω⁻¹`.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_232623

/-- The local expression, in the extended chart at `x`, of a 2-form `ω` on `M` whose value at
`z` is read in the coordinates of `chartAt z`. -/
noncomputable def localForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (σ : M → E [⋀^Fin 2]→L[ℝ] ℝ) (x : M) : E → E [⋀^Fin 2]→L[ℝ] ℝ :=
  fun y => (σ ((extChartAt I x).symm y)).compContinuousLinearMap
    (tangentCoordChange I x ((extChartAt I x).symm y) ((extChartAt I x).symm y))

/-- `ω` is a smooth closed 2-form: in every chart its local expression is `C^∞` and has
vanishing exterior derivative. -/
def IsSmoothClosedTwoForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (σ : M → E [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ x : M, ContDiffOn ℝ ∞ (localForm I σ x) (extChartAt I x).target ∧
    ∀ y ∈ (extChartAt I x).target, extDeriv (localForm I σ x) y = 0

/-- A symplectic form: smooth, closed and nondegenerate at every point. -/
def IsSymplecticForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (σ : M → E [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  IsSmoothClosedTwoForm I σ ∧ ∀ x : M, ∀ v : E, (∀ w : E, σ x ![v, w] = 0) → v = 0

/-- A Kähler form on a complex manifold modelled on `ℂ^m`: a smooth closed real 2-form,
invariant under the complex structure `J = i •` and with `σ (v, J v) > 0` for `v ≠ 0`. -/
def IsKahlerForm {m : ℕ} {K : Type*} [TopologicalSpace K]
    [ChartedSpace (EuclideanSpace ℂ (Fin m)) K]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) 1 K]
    (σ : K → EuclideanSpace ℂ (Fin m) [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  IsSmoothClosedTwoForm 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) σ ∧
    (∀ x : K, ∀ v w : EuclideanSpace ℂ (Fin m),
      σ x ![Complex.I • v, Complex.I • w] = σ x ![v, w]) ∧
    ∀ x : K, ∀ v : EuclideanSpace ℂ (Fin m), v ≠ 0 → 0 < σ x ![v, Complex.I • v]

theorem main :
    ∀ (d : ℕ) (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ S]
      (σ : S → EuclideanSpace ℝ (Fin d) [⋀^Fin 2]→L[ℝ] ℝ),
      IsSymplecticForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) σ →
      ∃ (m : ℕ) (K : Type) (_ : TopologicalSpace K) (_ : T2Space K)
        (_ : SecondCountableTopology K) (_ : ChartedSpace (EuclideanSpace ℂ (Fin m)) K)
        (_ : IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω K)
        (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) ∞ K)
        (σK : K → EuclideanSpace ℂ (Fin m) [⋀^Fin 2]→L[ℝ] ℝ) (π : K → S),
        IsKahlerForm σK ∧
        ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ π ∧
        Function.Surjective π ∧
        (∀ x : K, Function.Surjective
          (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) π x)) ∧
        ∀ (x : K) (v : EuclideanSpace ℂ (Fin m)) (α : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
          (∀ w : EuclideanSpace ℂ (Fin m), σK x ![v, w] =
            α (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) π x w)) →
          ∀ u : EuclideanSpace ℝ (Fin d), σ (π x) ![mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin m))
            𝓘(ℝ, EuclideanSpace ℝ (Fin d)) π x v, u] = α u := by
  sorry

end OMA.S_mo_232623
