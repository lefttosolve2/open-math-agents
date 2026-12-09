import Mathlib

/-!
# A cohomology associated to a symplectic manifold

Source: https://mathoverflow.net/questions/306116

For a symplectic manifold `(M, ω)`, let
`Ω^k_ω(M) = { α ∈ Ω^k(M) | α ∧ ω is an exact form }`
with the standard exterior derivative `d`, yielding cohomology spaces `H^k_ω(M)`.
Does this cohomology depend on choosing the symplectic structure `ω`?
-/

open TopologicalSpace Manifold MeasureTheory
open scoped Manifold Topology

namespace OMA.S_mo_306116

/-- A `k`-form on a smooth `m`-manifold `M` modeled on `Fin m → ℝ`:
at each `x : M`, a continuous alternating `k`-linear functional on `T_x M = Fin m → ℝ`. -/
abbrev Form (m k : ℕ) (M : Type) : Type :=
  M → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ

/-- Underlying pointwise evaluation function `M → (Fin k → Fin m → ℝ) → ℝ` of a `k`-form. -/
abbrev RawForm (m k : ℕ) (M : Type) : Type :=
  M → (Fin k → Fin m → ℝ) → ℝ

/-- Evaluate a `k`-form as a raw function (injective and `ℝ`-linear on `Form m k M`). -/
def toRawForm {m k : ℕ} {M : Type} (α : Form m k M) : RawForm m k M :=
  fun x v => α x v

/-- Pointwise wedge product of alternating forms on `Fin m → ℝ`
via Mathlib's shuffle sum `AlternatingMap.domCoprod`. -/
noncomputable def wedgeAlt {m k l : ℕ}
    (α : (Fin m → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ)
    (β : (Fin m → ℝ) [⋀^Fin l]→ₗ[ℝ] ℝ) :
    (Fin m → ℝ) [⋀^Fin (k + l)]→ₗ[ℝ] ℝ :=
  ((LinearMap.mul' ℝ ℝ).compAlternatingMap (α.domCoprod β)).domDomCongr finSumFinEquiv

/-- Pullback of a `k`-form `α` along the inverse of a chart `e`
into `e.target ⊆ Fin m → ℝ`. -/
noncomputable def chartPullback {m k : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    (e : OpenPartialHomeomorph M (Fin m → ℝ)) (α : Form m k M)
    (y : Fin m → ℝ) : (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  (α (e.symm y)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) e.symm y)

/-- A `k`-form `α` on `M` is smooth (`C^∞`) if its representation in every chart
`e ∈ atlas (Fin m → ℝ) M` is `C^∞` on `e.target`. -/
def IsSmoothForm {m k : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    (α : Form m k M) : Prop :=
  ∀ e ∈ atlas (Fin m → ℝ) M, ContDiffOn ℝ (⊤ : ℕ∞) (chartPullback e α) e.target

/-- Exterior derivative `dα` of a `k`-form `α` on `M`, computed in the chart at `x`
using Mathlib's `extDeriv`. -/
noncomputable def extDerivM {m k : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    (α : Form m k M) (x : M) : (Fin m → ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  (extDeriv (chartPullback (chartAt (Fin m → ℝ) x) α)
    (chartAt (Fin m → ℝ) x x)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) (chartAt (Fin m → ℝ) x) x)

/-- A symplectic form on `M`: a smooth, closed, pointwise nondegenerate `2`-form. -/
def IsSymplecticForm {m : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    (ω : Form m 2 M) : Prop :=
  IsSmoothForm ω ∧
  extDerivM ω = 0 ∧
  ∀ (x : M) (v : Fin m → ℝ), (∀ w : Fin m → ℝ, ω x ![v, w] = 0) → v = 0

/-- Membership in `Ω^k_ω(M)`: `α` is a smooth `k`-form such that `α ∧ ω` is an exact
`(k + 2)`-form on `M`. -/
def IsOmegaW {m k : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    (ω : Form m 2 M) (α : Form m k M) : Prop :=
  IsSmoothForm α ∧
  ∃ β : Form m (k + 1) M, IsSmoothForm β ∧
    ∀ x : M, (extDerivM β x).toAlternatingMap =
      wedgeAlt (α x).toAlternatingMap (ω x).toAlternatingMap

/-- Cocycles `Z^k_ω(M) = { α ∈ Ω^k_ω(M) | dα = 0 }`. -/
def IsCocycleW {m k : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    (ω : Form m 2 M) (α : Form m k M) : Prop :=
  IsOmegaW ω α ∧ extDerivM α = 0

/-- Coboundaries `B^k_ω(M) = d(Ω^{k-1}_ω(M))` (and `{0}` for `k = 0`). -/
def IsCoboundaryW {m : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    (ω : Form m 2 M) : ∀ {k : ℕ}, Form m k M → Prop
  | 0, α => α = 0
  | k + 1, α => ∃ β : Form m k M, IsOmegaW ω β ∧ extDerivM β = α

/-- The `ℝ`-subspace of cocycles `Z^k_ω(M)` (note `{ toRawForm α | IsCocycleW ω α }` is already
an `ℝ`-linear subspace of `RawForm m k M`, so its `Submodule.span` has the same carrier). -/
noncomputable def cocycleSubmodule {m : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    (ω : Form m 2 M) (k : ℕ) : Submodule ℝ (RawForm m k M) :=
  Submodule.span ℝ { α : RawForm m k M | ∃ α' : Form m k M, toRawForm α' = α ∧ IsCocycleW ω α' }

/-- The `ℝ`-subspace of coboundaries `B^k_ω(M)` pulled back into `Z^k_ω(M)`. -/
noncomputable def coboundarySubmodule {m : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    (ω : Form m 2 M) (k : ℕ) : Submodule ℝ (cocycleSubmodule ω k) :=
  (Submodule.span ℝ
    { α : RawForm m k M | ∃ α' : Form m k M, toRawForm α' = α ∧ IsCoboundaryW ω α' }).comap
    (cocycleSubmodule ω k).subtype

/-- The cohomology `ℝ`-vector space `H^k_ω(M) = Z^k_ω(M) / B^k_ω(M)`. -/
abbrev SympCohomology {m : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    (ω : Form m 2 M) (k : ℕ) : Type :=
  ↥(cocycleSubmodule ω k) ⧸ (coboundarySubmodule ω k)


/-- Does the cohomology `H^k_ω(M)` depend on choosing the symplectic structure `ω`? -/
theorem main :
    ∃ (m : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : ConnectedSpace M)
      (_ : ChartedSpace (Fin m → ℝ) M)
      (_ : IsManifold 𝓘(ℝ, Fin m → ℝ) (⊤ : ℕ∞) M)
      (ω₁ ω₂ : Form m 2 M),
      IsSymplecticForm ω₁ ∧ IsSymplecticForm ω₂ ∧
      ∃ k : ℕ, ¬ Nonempty (SympCohomology ω₁ k ≃ₗ[ℝ] SympCohomology ω₂ k) := by
  sorry

end OMA.S_mo_306116
