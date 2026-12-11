import Mathlib

/-!
# Serre Spectral Sequence and Cohomology Ring of Circle Bundles

Source: https://mathoverflow.net/questions/204322

Given an oriented circle bundle `S¹ → E → B` with Euler class `e ∈ H²(B)`, the
Serre spectral sequence (equivalently the Gysin sequence) yields an additive
isomorphism `H*(E) ≅ (coker e ⊗ 1) ⊕ (ker e ⊗ α)` over a field such as `ℝ`,
where `coker e` and `ker e` are the cokernel and kernel of cupping with `e` on
`H*(B)` and `α` is the degree-1 generator of `H¹(S¹)`. The question asks whether
this isomorphism always holds on the level of `(coker e)`-modules.

We formalize this over `ℝ` via de Rham cohomology of smooth closed connected
manifolds and smooth principal `Circle`-bundles `π : E → B`, with Euler class
represented by the Chern-Weil curvature form `ω` of a connection 1-form `θ`
(`π* ω = -dθ`).
-/

namespace OMA.S_mo_204322

open Manifold
open scoped Manifold BigOperators

/-- Model Euclidean space of dimension `d`. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Raw `k`-forms on a smooth `d`-manifold `M` (fiberwise continuous alternating
`k`-linear forms on the tangent space `TangentSpace (𝓡 d) x = Euc d`). -/
abbrev RawForm (d : ℕ) (M : Type) (k : ℕ) :=
  M → (Euc d) [⋀^Fin k]→L[ℝ] ℝ

/-- Local coordinate representation of a raw `k`-form in a chart `e`. -/
noncomputable def chartRep {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {k : ℕ}
    (e : OpenPartialHomeomorph M (Euc d)) (ω : RawForm d M k) :
    Euc d → (Euc d) [⋀^Fin k]→L[ℝ] ℝ :=
  fun y => (ω (e.symm y)).compContinuousLinearMap (mfderiv (𝓡 d) (𝓡 d) e.symm y)

/-- A raw `k`-form is smooth (`C^∞`) if its local representation in every chart
of the atlas is `C^∞` on the chart target. -/
def IsSmoothForm {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {k : ℕ} (ω : RawForm d M k) : Prop :=
  ∀ e ∈ atlas (Euc d) M, ContDiffOn ℝ (⊤ : ℕ∞) (chartRep e ω) e.target

/-- Pullback of a raw `k`-form along a map `f : M → N`. -/
noncomputable def pullbackForm {dM dN : ℕ} {M N : Type}
    [TopologicalSpace M] [ChartedSpace (Euc dM) M]
    [TopologicalSpace N] [ChartedSpace (Euc dN) N] {k : ℕ}
    (f : M → N) (ω : RawForm dN N k) : RawForm dM M k :=
  fun x => (ω (f x)).compContinuousLinearMap (mfderiv (𝓡 dM) (𝓡 dN) f x)

/-- Exterior derivative of a raw `k`-form on `M`, computed in `chartAt`. -/
noncomputable def dForm {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {k : ℕ} (ω : RawForm d M k) : RawForm d M (k + 1) :=
  fun x =>
    extDerivWithin (chartRep (chartAt (Euc d) x) ω)
      (chartAt (Euc d) x).target (chartAt (Euc d) x x)

/-- Pointwise multilinear product `(v ↦ α (v ∘ inl) * β (v ∘ inr))` used to
build the exterior (wedge) product. -/
noncomputable def mulTensorMLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p q : ℕ} (α : V [⋀^Fin p]→L[ℝ] ℝ) (β : V [⋀^Fin q]→L[ℝ] ℝ) :
    MultilinearMap ℝ (fun _ : Fin (p + q) => V) ℝ :=
  ((LinearMap.mul' ℝ ℝ).compMultilinearMap
    (α.toAlternatingMap.toMultilinearMap.domCoprod
      β.toAlternatingMap.toMultilinearMap)).domDomCongr finSumFinEquiv

/-- Exterior (wedge) product of continuous alternating forms, normalized as the
sum over `(p, q)`-shuffles so `d(α ∧ β) = dα ∧ β + (-1)^p α ∧ dβ`. -/
noncomputable def wedgeCALM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p q : ℕ} (α : V [⋀^Fin p]→L[ℝ] ℝ) (β : V [⋀^Fin q]→L[ℝ] ℝ) :
    V [⋀^Fin (p + q)]→L[ℝ] ℝ :=
  { toAlternatingMap :=
      (((Nat.factorial p * Nat.factorial q : ℝ)⁻¹) •
        (MultilinearMap.alternatization (mulTensorMLM α β)))
    cont :=
      Continuous.congr
        ((continuous_finsetSum Finset.univ fun σ _ =>
          ((α.cont.comp (continuous_pi fun i =>
              continuous_apply (σ (finSumFinEquiv (Sum.inl i))))).mul
            (β.cont.comp (continuous_pi fun j =>
              continuous_apply (σ (finSumFinEquiv (Sum.inr j)))))).const_smul
            (Equiv.Perm.sign σ)).const_smul
          ((Nat.factorial p * Nat.factorial q : ℝ)⁻¹))
        (fun v =>
          Eq.symm (Eq.trans
            (AlternatingMap.smul_apply _ _ v)
            (congrArg ((Nat.factorial p * Nat.factorial q : ℝ)⁻¹ • ·)
              (Eq.trans
                (MultilinearMap.alternatization_apply (mulTensorMLM α β) v)
                (Finset.sum_congr rfl fun _ _ => rfl))))) }

/-- Pointwise exterior (wedge) product of raw differential forms on `M`. -/
noncomputable def wedgeForm {d : ℕ} {M : Type} {p q : ℕ}
    (ω : RawForm d M p) (η : RawForm d M q) : RawForm d M (p + q) :=
  fun x => wedgeCALM (ω x) (η x)

/-- A raw `k`-form is closed if it is smooth and has vanishing exterior derivative. -/
def IsClosedForm {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {k : ℕ} (ω : RawForm d M k) : Prop :=
  IsSmoothForm ω ∧ dForm ω = 0

/-- A raw `k`-form is exact if `k = 0` and `ω = 0`, or `k = k' + 1` and `ω = dη`
for some smooth `k'`-form `η`. -/
def IsExactForm {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] : {k : ℕ} → RawForm d M k → Prop
  | 0, ω => ω = 0
  | _ + 1, ω => ∃ η, IsSmoothForm η ∧ dForm η = ω

/-- A smooth principal `Circle`-bundle `π : E → B` between smooth manifolds,
with smooth `Circle`-action `act` and smooth equivariant local trivializations. -/
structure IsPrincipalCircleBundle (dB dE : ℕ) {B E : Type}
    [TopologicalSpace B] [ChartedSpace (Euc dB) B]
    [TopologicalSpace E] [ChartedSpace (Euc dE) E]
    (π : E → B) (act : Circle → E → E) : Prop where
  smooth_proj : ContMDiff (𝓡 dE) (𝓡 dB) (⊤ : ℕ∞) π
  smooth_act :
    ContMDiff ((𝓡 1).prod (𝓡 dE)) (𝓡 dE) (⊤ : ℕ∞) (fun p : Circle × E => act p.1 p.2)
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ z₁ z₂ x, act (z₁ * z₂) x = act z₁ (act z₂ x)
  proj_act : ∀ z x, π (act z x) = π x
  local_triv : ∀ b : B,
    ∃ (U : Set B) (triv : OpenPartialHomeomorph E (B × Circle)),
      IsOpen U ∧ b ∈ U ∧
      triv.source = π ⁻¹' U ∧ triv.target = U ×ˢ Set.univ ∧
      (∀ x ∈ triv.source, (triv x).1 = π x) ∧
      (∀ z x, x ∈ triv.source → triv (act z x) = ((triv x).1, z * (triv x).2)) ∧
      ContMDiffOn (𝓡 dE) ((𝓡 dB).prod (𝓡 1)) (⊤ : ℕ∞) triv triv.source ∧
      ContMDiffOn ((𝓡 dB).prod (𝓡 1)) (𝓡 dE) (⊤ : ℕ∞) triv.symm triv.target

/-- Fundamental vertical tangent vector of a principal `Circle`-action at `x`,
normalized to period `1` via `t ↦ Circle.exp (2πt)`. -/
noncomputable def verticalVec {dE : ℕ} {E : Type}
    [TopologicalSpace E] [ChartedSpace (Euc dE) E]
    (act : Circle → E → E) (x : E) : Euc dE :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 dE) (fun t : ℝ => act (Circle.exp (2 * Real.pi * t)) x) 0 (1 : ℝ)

/-- A connection 1-form on a principal `Circle`-bundle: smooth, `Circle`-invariant,
and evaluating to `1` on the fundamental vertical vector field. -/
def IsConnectionForm {dE : ℕ} {E : Type}
    [TopologicalSpace E] [ChartedSpace (Euc dE) E]
    (act : Circle → E → E) (θ : RawForm dE E 1) : Prop :=
  IsSmoothForm θ ∧
    (∀ z : Circle, pullbackForm (act z) θ = θ) ∧
    (∀ x : E, θ x (fun _ => verticalVec act x) = 1)

/-- Underlying function of a raw `k`-form `(x, v) ↦ ω x v` (injective and
`ℝ`-linear, living in a pure function space over `ℝ` with no instance diamonds). -/
def rawToFun {d : ℕ} {M : Type} {k : ℕ} (ω : RawForm d M k) :
    M → (Fin k → Euc d) → ℝ :=
  fun x v => ω x v

/-- Closed `k`-forms as an `ℝ`-vector space (defined on smooth manifolds). -/
noncomputable def ClosedSubmodule (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (𝓡 d) (⊤ : ℕ∞) M] (k : ℕ) :
    Submodule ℝ (M → (Fin k → Euc d) → ℝ) :=
  Submodule.span ℝ {f | ∃ ω : RawForm d M k, IsClosedForm ω ∧ f = rawToFun ω}

/-- Exact `k`-forms as a submodule of `ClosedSubmodule d M k`. -/
noncomputable def ExactSubmodule (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (𝓡 d) (⊤ : ℕ∞) M] (k : ℕ) :
    Submodule ℝ (ClosedSubmodule d M k) :=
  Submodule.comap (ClosedSubmodule d M k).subtype
    (Submodule.span ℝ {f | ∃ ω : RawForm d M k, IsExactForm ω ∧ f = rawToFun ω})

/-- The `k`-th de Rham cohomology group `H^k_dR(M; ℝ)`. -/
abbrev DeRham (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (𝓡 d) (⊤ : ℕ∞) M] (k : ℕ) :=
  (ClosedSubmodule d M k) ⧸ (ExactSubmodule d M k)

/-- The cohomology class of a closed `k`-form. -/
noncomputable def drMk {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (𝓡 d) (⊤ : ℕ∞) M] {k : ℕ}
    (ω : RawForm d M k) (hω : IsClosedForm ω) : DeRham d M k :=
  Submodule.Quotient.mk ⟨rawToFun ω, Submodule.subset_span ⟨ω, hω, rfl⟩⟩

/-- Image of cupping with `e = [ω] ∈ H²_dR(B)` inside `H^k_dR(B)`. -/
noncomputable def ImCupE {dB : ℕ} {B : Type} [TopologicalSpace B]
    [ChartedSpace (Euc dB) B] [IsManifold (𝓡 dB) (⊤ : ℕ∞) B]
    (ω : RawForm dB B 2) : (k : ℕ) → Submodule ℝ (DeRham dB B k)
  | 0 => ⊥
  | 1 => ⊥
  | k + 2 =>
      Submodule.span ℝ
        {q : DeRham dB B (k + 2) |
          ∃ (η : RawForm dB B k), IsClosedForm η ∧
            ∃ (h : IsClosedForm (wedgeForm η ω)), q = drMk (wedgeForm η ω) h}

/-- `coker(· ∧ e)` in degree `k`. -/
abbrev CokerE {dB : ℕ} {B : Type} [TopologicalSpace B]
    [ChartedSpace (Euc dB) B] [IsManifold (𝓡 dB) (⊤ : ℕ∞) B]
    (ω : RawForm dB B 2) (k : ℕ) :=
  DeRham dB B k ⧸ ImCupE ω k

/-- `ker(· ∧ e)` in degree `k` (submodule of `H^k_dR(B)`). -/
noncomputable def KerE {dB : ℕ} {B : Type} [TopologicalSpace B]
    [ChartedSpace (Euc dB) B] [IsManifold (𝓡 dB) (⊤ : ℕ∞) B]
    (ω : RawForm dB B 2) (k : ℕ) : Submodule ℝ (DeRham dB B k) :=
  Submodule.span ℝ
    {q : DeRham dB B k |
      ∃ (η : RawForm dB B k) (hη : IsClosedForm η),
        IsExactForm (wedgeForm η ω) ∧ q = drMk η hη}

/-- Degree-shifted kernel `(ker e ⊗ α)^k`: the zero submodule in degree `0`,
and `KerE ω k'` in degree `k' + 1`. -/
noncomputable def KerEShift {dB : ℕ} {B : Type} [TopologicalSpace B]
    [ChartedSpace (Euc dB) B] [IsManifold (𝓡 dB) (⊤ : ℕ∞) B]
    (ω : RawForm dB B 2) : (k : ℕ) → Submodule ℝ (DeRham dB B (k - 1))
  | 0 => ⊥
  | k + 1 => KerE ω k

/-- Does every smooth principal `Circle`-bundle `S¹ → E → B` over a smooth
compact connected manifold `B` with Euler form `ω` (`π* ω = -dθ`) admit a
graded `(coker e)`-module isomorphism
`H*_dR(E) ≅ (coker e ⊗ 1) ⊕ (ker e ⊗ α)`? -/
theorem main :
    ∀ (dB dE : ℕ) (B E : Type)
      [TopologicalSpace B] [CompactSpace B] [ConnectedSpace B] [T2Space B]
      [ChartedSpace (Euc dB) B] [IsManifold (𝓡 dB) (⊤ : ℕ∞) B]
      [TopologicalSpace E] [CompactSpace E] [ConnectedSpace E] [T2Space E]
      [ChartedSpace (Euc dE) E] [IsManifold (𝓡 dE) (⊤ : ℕ∞) E]
      (π : E → B) (act : Circle → E → E)
      (θ : RawForm dE E 1) (ω : RawForm dB B 2),
      IsPrincipalCircleBundle dB dE π act →
      IsConnectionForm act θ →
      IsClosedForm ω →
      pullbackForm π ω = -dForm θ →
      ∃ Φ : ∀ k : ℕ, DeRham dE E k ≃ₗ[ℝ] CokerE ω k × KerEShift ω k,
        (∀ (p q : ℕ) (a : RawForm dB B p), IsClosedForm a →
            ∀ (x : RawForm dE E q) (hx : IsClosedForm x)
              (hax : IsClosedForm (wedgeForm (pullbackForm π a) x))
              (ηc : RawForm dB B q) (hηc : IsClosedForm ηc)
              (haηc : IsClosedForm (wedgeForm a ηc)),
          Submodule.Quotient.mk (drMk ηc hηc) = (Φ q (drMk x hx)).1 →
          (Φ (p + q) (drMk (wedgeForm (pullbackForm π a) x) hax)).1 =
            Submodule.Quotient.mk (drMk (wedgeForm a ηc) haηc)) ∧
        (∀ (p q : ℕ) (a : RawForm dB B p), IsClosedForm a →
            ∀ (x : RawForm dE E (q + 1)) (hx : IsClosedForm x)
              (hax : IsClosedForm (wedgeForm (pullbackForm π a) x))
              (ηk : RawForm dB B q) (hηk : IsClosedForm ηk)
              (haηk : IsClosedForm (wedgeForm a ηk)),
          ((Φ (q + 1) (drMk x hx)).2 : KerE ω q).val = drMk ηk hηk →
          ((Φ (p + (q + 1)) (drMk (wedgeForm (pullbackForm π a) x) hax)).2 :
            KerE ω (p + q)).val = drMk (wedgeForm a ηk) haηk) ∧
        (∀ (p : ℕ) (a : RawForm dB B (p + 1)), IsClosedForm a →
            ∀ (x : RawForm dE E 0), IsClosedForm x →
              ∀ (hax : IsClosedForm (wedgeForm (pullbackForm π a) x)),
          ((Φ ((p + 1) + 0) (drMk (wedgeForm (pullbackForm π a) x) hax)).2 :
            KerE ω p).val = 0) := by
  sorry

end OMA.S_mo_204322
