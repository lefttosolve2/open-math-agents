import Mathlib

/-!
# Is there a differential form which corresponds to an eigenvalue of the homomorphism in cohomology?

Source: https://mathoverflow.net/questions/474352
Credit: @nlhoahiep

Question, as the source states it: "Let M be a closed manifold and f : M → M be a diffeomorphism.
Suppose the homomorphism f* : H^k(M; ℝ) → H^k(M; ℝ) has an eigenvalue λ ∈ ℝ. Note that λ is
algebraic but possibly not integer. Does there always exist closed and not exact differential form
α ∈ Ω^k(M) such that f₁*(α) = λα for some diffeomorphism f₁ homotopic to f?"

Conventions (standard readings, none stated otherwise in the source):
* A closed manifold is a compact, Hausdorff, second-countable smooth (`C^∞`) manifold without
  boundary, modelled on a finite-dimensional real normed space `E : Type u` with `M : Type v`
  (`FiniteDimensional ℝ E`, `CompactSpace M`, `T2Space M`, `SecondCountableTopology M`,
  `ChartedSpace E M`, `IsManifold 𝓘(ℝ, E) ∞ M`).
* Diffeomorphisms `f, f₁` are `C^∞` diffeomorphisms `M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M`
  (`Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M ∞`).
* "Homotopic" means continuously homotopic (`ContinuousMap.Homotopic` on the underlying
  continuous maps `C(M, M)`), which for smooth maps between smooth manifolds is equivalent to
  smooth homotopy (and distinct from isotopy, matching the source's wording).
* Smooth differential `k`-forms `Ω^k(M)` are encoded as `Form E M k`: sections
  `x ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℝ` whose local chart representations `coeff` are
  `C^∞` on every `(chartAt E c).target`.
* Closedness (`IsClosedForm`) and exactness (`IsExactForm`) are defined using Mathlib's `extDeriv`
  on local chart representations (with exact `0`-forms being `0`). Although Mathlib's `extDeriv`
  differs from some conventions by a nonzero factor `k + 1`, this leaves closedness, exactness,
  and de Rham cohomology unchanged.
* By de Rham's theorem, `λ ∈ ℝ` is an eigenvalue of `f* : H^k(M; ℝ) → H^k(M; ℝ)` iff there exists
  a closed, non-exact `ω : Form E M k` such that `f* ω - λ • ω` is exact. The source's remark that
  `λ` is algebraic is an automatic consequence for closed manifolds, not an extra hypothesis.

`main` states the positive answer.
-/

namespace OMA.S_mo_474352

open scoped Manifold ContDiff

universe u v

/-- A (not necessarily smooth) differential `k`-form on a manifold `M` modelled on `E`. -/
abbrev RawForm (E : Type u) (M : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (k : ℕ) :=
  (x : M) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℝ

/-- Local coordinate representation of a `k`-form `w` in the chart `chartAt E c`. -/
noncomputable def coeff {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}
    (w : RawForm E M k) (c : M) (y : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  (w ((chartAt E c).symm y)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E c).symm y)

/-- A smooth (`C^∞`) differential `k`-form on a manifold `M` modelled on `E`. -/
structure Form (E : Type u) (M : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (k : ℕ) where
  val : RawForm E M k
  smooth : ∀ c : M, ContDiffOn ℝ ∞ (coeff val c) (chartAt E c).target

/-- Pullback of a `k`-form along a diffeomorphism `f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M`. -/
noncomputable def pullback {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}
    (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (w : Form E M k) : RawForm E M k :=
  fun x => (w.val (f x)).compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x)

/-- A smooth `k`-form is closed if its exterior derivative vanishes in every chart. -/
def IsClosedForm {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}
    (w : Form E M k) : Prop :=
  ∀ c : M, ∀ y ∈ (chartAt E c).target, extDeriv (coeff w.val c) y = 0

/-- A `k`-form `w` is exact if `k = 0` and `w = 0`, or `k = m + 1` and `w = dβ` for some
smooth `m`-form `β` (checked in every chart). -/
def IsExactForm {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] : {k : ℕ} → RawForm E M k → Prop
  | 0, w => ∀ x, w x = 0
  | m + 1, w =>
    ∃ β : Form E M m, ∀ c : M, ∀ y ∈ (chartAt E c).target,
      extDeriv (coeff β.val c) y = coeff w c y

theorem main :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type v) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (k : ℕ) (lam : ℝ),
      (∃ w : Form E M k, IsClosedForm w ∧ ¬ IsExactForm w.val ∧
        IsExactForm (E := E) (M := M) (k := k) (fun x => pullback f w x - lam • w.val x)) →
      ∃ (α : Form E M k) (f₁ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M),
        ContinuousMap.Homotopic ⟨f₁, f₁.continuous⟩ ⟨f, f.continuous⟩ ∧
        IsClosedForm α ∧ ¬ IsExactForm α.val ∧
        ∀ x : M, pullback f₁ α x = lam • α.val x := by
  sorry

end OMA.S_mo_474352
