import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.Alternating.DomCoprod

/-!
# Harmonic 1-forms on a cohomology torus

Source: https://mathoverflow.net/questions/497995 (asked by cellular, 2025-07-19).

Let `M` be a closed smooth `n`-manifold whose de Rham cohomology is isomorphic as a graded ring to
the de Rham cohomology of the smooth `n`-torus `Tⁿ`. Given a Riemannian metric `g` on `M` and a
`g`-harmonic 1-form `ω ∈ Ω¹(M)`, is `⋆ω` necessarily expressible as a wedge product
`β₁ ∧ ⋯ ∧ β_{n-1}` of closed smooth 1-forms `β₁, …, β_{n-1} ∈ Ω¹(M)`?
-/

open Set
open scoped BigOperators Manifold

namespace OMA.S_mo_497995

/-- Standard `n`-dimensional Euclidean model space `ℝⁿ`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Wedge product `α ∧ β` of real-valued alternating multilinear forms of degrees `k` and `l`. -/
noncomputable def wedgeAlt {V : Type} [AddCommGroup V] [Module ℝ V] {k l : ℕ}
    (α : V [⋀^Fin k]→ₗ[ℝ] ℝ) (β : V [⋀^Fin l]→ₗ[ℝ] ℝ) : V [⋀^Fin (k + l)]→ₗ[ℝ] ℝ :=
  ((TensorProduct.lid ℝ ℝ).toLinearMap.compAlternatingMap (α.domCoprod β)).domDomCongr
    finSumFinEquiv

/-- Iterated wedge product `β₀ ∧ ⋯ ∧ β_{m-1}` of `m` covectors on `V`. -/
noncomputable def wedgeCovectors {V : Type} [AddCommGroup V] [Module ℝ V] :
    ∀ {m : ℕ}, (Fin m → (V [⋀^Fin 1]→ₗ[ℝ] ℝ)) → (V [⋀^Fin m]→ₗ[ℝ] ℝ)
  | 0, _ => AlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1
  | m + 1, β =>
      (wedgeAlt (β 0) (wedgeCovectors (fun i => β i.succ))).domDomCongr
        (finCongr (Nat.one_add m))

/-- Pullback of a pointwise `k`-form on `M` to the target open set of a local chart `e`. -/
noncomputable def chartPullbackForm {n k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (e : OpenPartialHomeomorph M (Euc n))
    (α : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→ₗ[ℝ] ℝ) (u : Euc n) :
    Euc n [⋀^Fin k]→ₗ[ℝ] ℝ :=
  (α (e.symm u)).compLinearMap (mfderiv (𝓡 n) (𝓡 n) e.symm u).toLinearMap

/-- A smooth differential `k`-form `α ∈ Ωᵏ(M)` on a smooth `n`-manifold `M`. -/
structure DiffForm (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M] (k : ℕ) where
  toFun : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→ₗ[ℝ] ℝ
  smooth_chart : ∀ e ∈ atlas (Euc n) M, ∀ v : Fin k → Euc n,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => chartPullbackForm e toFun u v) e.target

/-- Zero differential `k`-form on `M`. -/
noncomputable def zeroForm (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (k : ℕ) : DiffForm n M k where
  toFun _ := 0
  smooth_chart _ _ _ := contDiffOn_const

/-- Constant unit `0`-form `1 ∈ Ω⁰(M)` on `M`. -/
noncomputable def unitZeroForm (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M] :
    DiffForm n M 0 where
  toFun x := AlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) x) (Fin 0) 1
  smooth_chart _ _ _ := contDiffOn_const

/-- Pointwise addition of smooth differential `k`-forms. -/
noncomputable def addForm {n k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (α β : DiffForm n M k) : DiffForm n M k where
  toFun x := α.toFun x + β.toFun x
  smooth_chart e he v := (α.smooth_chart e he v).add (β.smooth_chart e he v)

/-- Pointwise subtraction of smooth differential `k`-forms. -/
noncomputable def subForm {n k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (α β : DiffForm n M k) : DiffForm n M k where
  toFun x := α.toFun x - β.toFun x
  smooth_chart e he v := (α.smooth_chart e he v).sub (β.smooth_chart e he v)

/-- Real scalar multiplication on smooth differential `k`-forms. -/
noncomputable def smulForm {n k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (c : ℝ) (α : DiffForm n M k) : DiffForm n M k where
  toFun x := c • α.toFun x
  smooth_chart e he v := contDiffOn_const.smul (α.smooth_chart e he v)

/-- The exterior derivative relation `dα = η` for `α ∈ Ωᵏ(M)` and `η ∈ Ωᵏ⁺¹(M)`, expressed in
every smooth chart by Cartan's alternating directional-derivative formula. -/
def IsExtDeriv {n k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (α : DiffForm n M k) (η : DiffForm n M (k + 1)) : Prop :=
  ∀ e ∈ atlas (Euc n) M, ∀ u ∈ e.target, ∀ v : Fin (k + 1) → Euc n,
    chartPullbackForm e η.toFun u v =
      ∑ r : Fin (k + 1),
        (-1 : ℝ) ^ (r : ℕ) *
          fderiv ℝ (fun y => chartPullbackForm e α.toFun y (r.removeNth v)) u (v r)

/-- A smooth `k`-form `α ∈ Ωᵏ(M)` is closed if `dα = 0`. -/
def IsClosedForm {n k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (α : DiffForm n M k) : Prop :=
  IsExtDeriv α (zeroForm n M (k + 1))

/-- A smooth `k`-form `α ∈ Ωᵏ(M)` is exact if `α = 0` (for `k = 0`) or `α = dγ` for some
`γ ∈ Ωᵏ⁻¹(M)` (for `k ≥ 1`). -/
def IsExactForm {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M] :
    ∀ {k : ℕ}, DiffForm n M k → Prop
  | 0, α => α = zeroForm n M 0
  | _ + 1, α => ∃ γ : DiffForm n M _, IsExtDeriv γ α

/-- Pointwise wedge-product relation `γ = α ∧ β` for smooth forms. -/
def IsWedgeForm {n k l : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (α : DiffForm n M k) (β : DiffForm n M l) (γ : DiffForm n M (k + l)) : Prop :=
  ∀ x : M, γ.toFun x = wedgeAlt (α.toFun x) (β.toFun x)

/-- Graded `ℝ`-algebra isomorphism `H*_{dR}(M) ≅ H*_{dR}(N)` between the de Rham cohomology rings
of two smooth `n`-manifolds `M` and `N`, represented on closed forms modulo exact forms. -/
def DeRhamCohomologyRingIso (n : ℕ) (M N : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [TopologicalSpace N] [ChartedSpace (Euc n) N] : Prop :=
  ∃ Φ : ∀ k : ℕ, {α : DiffForm n M k // IsClosedForm α} →
      {β : DiffForm n N k // IsClosedForm β},
    (∀ k α, IsExactForm (Φ k α).1 ↔ IsExactForm α.1) ∧
    (∀ k (β : {β : DiffForm n N k // IsClosedForm β}),
      ∃ α, IsExactForm (subForm (Φ k α).1 β.1)) ∧
    (∀ k α₁ α₂ α₃, α₃.1 = addForm α₁.1 α₂.1 →
      IsExactForm (subForm (Φ k α₃).1 (addForm (Φ k α₁).1 (Φ k α₂).1))) ∧
    (∀ k (c : ℝ) α₁ α₂, α₂.1 = smulForm c α₁.1 →
      IsExactForm (subForm (Φ k α₂).1 (smulForm c (Φ k α₁).1))) ∧
    (∀ k l α β γ δ, IsWedgeForm α.1 β.1 γ.1 → IsWedgeForm (Φ k α).1 (Φ l β).1 δ →
      IsExactForm (subForm (Φ (k + l) γ).1 δ)) ∧
    (∀ u, u.1 = unitZeroForm n M → IsExactForm (subForm (Φ 0 u).1 (unitZeroForm n N)))

/-- Characterization of the smooth `n`-torus `Tⁿ = ℝⁿ / (2πℤ)ⁿ` up to smooth diffeomorphism via
its universal covering projection `p : ℝⁿ → T` (surjective local smooth diffeomorphism with fibers
the `(2πℤ)ⁿ`-cosets). -/
def IsSmoothTorus (n : ℕ) (T : Type) [TopologicalSpace T] [ChartedSpace (Euc n) T] : Prop :=
  ∃ p : Euc n → T,
    Function.Surjective p ∧
    (∀ u v : Euc n, p u = p v ↔ ∀ i : Fin n, ∃ m : ℤ, u i - v i = (m : ℝ) * (2 * Real.pi)) ∧
    (∀ u : Euc n, ∃ e : OpenPartialHomeomorph (Euc n) T,
      u ∈ e.source ∧ (∀ w ∈ e.source, e w = p w) ∧
      ContMDiffOn (𝓡 n) (𝓡 n) (⊤ : ℕ∞) e e.source ∧
      ContMDiffOn (𝓡 n) (𝓡 n) (⊤ : ℕ∞) e.symm e.target)

/-- A smooth `n`-manifold `M` is a cohomology `n`-torus if its de Rham cohomology ring is
isomorphic as a graded ring to that of the smooth `n`-torus `Tⁿ`. -/
def IsCohomologyTorus (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M] : Prop :=
  ∃ (T : Type) (_ : TopologicalSpace T) (_ : T2Space T) (_ : SecondCountableTopology T)
    (_ : CompactSpace T) (_ : ChartedSpace (Euc n) T) (_ : IsManifold (𝓡 n) (⊤ : ℕ∞) T),
    IsSmoothTorus n T ∧ DeRhamCohomologyRingIso n M T

/-- A smooth Riemannian metric `g` on a smooth `n`-manifold `M`. -/
structure RiemannianMetric (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M] where
  toFun : ∀ x : M, TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ
  symm : ∀ x u v, toFun x u v = toFun x v u
  pos : ∀ x u, u ≠ 0 → 0 < toFun x u u
  smooth_chart : ∀ e ∈ atlas (Euc n) M, ∀ v w : Euc n,
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u =>
        toFun (e.symm u) (mfderiv (𝓡 n) (𝓡 n) e.symm u v) (mfderiv (𝓡 n) (𝓡 n) e.symm u w))
      e.target

/-- A smooth orientation on a smooth `n`-manifold `M`, given by a nowhere-vanishing smooth
`n`-form `μ ∈ Ωⁿ(M)`. -/
structure SmoothOrientation (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M] where
  volForm : DiffForm n M n
  nonvanishing : ∀ x : M, volForm.toFun x ≠ 0

/-- Pointwise Riemannian volume element `vol ∈ ⋀ⁿ Tₓ*M` determined by `g` and the orientation `μ`:
evaluates to `1` on every positively oriented `gₓ`-orthonormal basis of `TₓM`. -/
def IsRiemannianVolAt {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (g : RiemannianMetric n M) (μ : SmoothOrientation n M) (x : M)
    (vol : TangentSpace (𝓡 n) x [⋀^Fin n]→ₗ[ℝ] ℝ) : Prop :=
  ∀ b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x),
    0 < μ.volForm.toFun x b →
    (∀ i j : Fin n, g.toFun x (b i) (b j) = if i = j then 1 else 0) →
    vol b = 1

/-- The defining relation `starω = ⋆ω ∈ Ωⁿ⁻¹(M)` for the Hodge star of a 1-form `ω ∈ Ω¹(M)`:
`α ∧ ⋆ω = ⟨α, ω⟩_g vol_g` for every `x ∈ M` and every covector `α ∈ Tₓ*M`. -/
def IsHodgeStar1 {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (g : RiemannianMetric n M) (μ : SmoothOrientation n M)
    (ω : DiffForm n M 1) (starω : DiffForm n M (n - 1)) (hn : 1 + (n - 1) = n) : Prop :=
  ∀ (x : M) (α : TangentSpace (𝓡 n) x [⋀^Fin 1]→ₗ[ℝ] ℝ) (w : TangentSpace (𝓡 n) x)
    (vol : TangentSpace (𝓡 n) x [⋀^Fin n]→ₗ[ℝ] ℝ),
    (∀ v, g.toFun x w v = ω.toFun x ![v]) →
    IsRiemannianVolAt g μ x vol →
    (wedgeAlt α (starω.toFun x)).domDomCongr (finCongr hn) = α ![w] • vol

/-- On a closed oriented Riemannian manifold, a 1-form `ω` with Hodge star `⋆ω` is harmonic
(`Δω = 0`) if and only if it is both closed (`dω = 0`) and coclosed (`d(⋆ω) = 0`). -/
def IsHarmonicOneForm {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (ω : DiffForm n M 1) (starω : DiffForm n M (n - 1)) : Prop :=
  IsClosedForm ω ∧ IsClosedForm starω

/-- On a closed oriented smooth cohomology `n`-torus `(M, g)` (`n ≥ 2`), is the Hodge star `⋆ω`
of every harmonic 1-form `ω ∈ Ω¹(M)` a wedge product of `n - 1` closed 1-forms on `M`? -/
theorem main :
    ∀ (n : ℕ) (hn : 2 ≤ n) (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M] [Nonempty M]
      [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) (⊤ : ℕ∞) M],
      IsCohomologyTorus n M →
      ∀ (g : RiemannianMetric n M) (μ : SmoothOrientation n M)
        (ω : DiffForm n M 1) (starω : DiffForm n M (n - 1)),
        IsHodgeStar1 g μ ω starω (Nat.add_sub_of_le (Nat.one_le_of_lt hn)) →
        IsHarmonicOneForm ω starω →
        ∃ β : Fin (n - 1) → DiffForm n M 1,
          (∀ j : Fin (n - 1), IsClosedForm (β j)) ∧
          ∀ x : M, starω.toFun x = wedgeCovectors (fun j => (β j).toFun x) := by
  sorry

end OMA.S_mo_497995
