import Mathlib

/-!
# Reduced C*-algebras of locally compact etale Hausdorff groupoids

Source: https://mathoverflow.net/questions/134030

Let `G` be an etale locally compact Hausdorff groupoid (second-countable) and let
`a ∈ C*_red(G)`. Is it true that for every `ε > 0` there exists `s ∈ C_c(G)` such that
(1) `‖a - s‖_red < ε` and (2) `supp(s) ⊆ supp(a)`?

Here `C*_red(G)` is realized via the left regular representations `λ_u` on `ℓ²(G_u)` over
units `u ∈ G^(0)` with `‖a‖_red = sup_{u ∈ G^(0)} ‖a_u‖`, and `supp(a)` is the closed support
`tsupport (j(a)) = closure {γ ∈ G | j(a)(γ) ≠ 0}` of Renault's continuous evaluation function
`j(a)(γ) = (a_{src γ} δ_{src γ})(γ)` extending the identity on `C_c(G)`.
-/

namespace OMA.S_mo_134030

/-- An etale topological groupoid structure on a topological space `G`, with unit space
`Set.range src`, multiplication on composable pairs `{(γ, η) | src γ = rng η}`, continuous
multiplication and inversion, and source map `src : G → Set.range src` a local
homeomorphism. -/
structure EtaleGroupoid (G : Type*) [TopologicalSpace G] where
  src : G → G
  rng : G → G
  mul : G → G → G
  inv : G → G
  src_src : ∀ γ : G, src (src γ) = src γ
  rng_src : ∀ γ : G, rng (src γ) = src γ
  src_rng : ∀ γ : G, src (rng γ) = rng γ
  rng_rng : ∀ γ : G, rng (rng γ) = rng γ
  src_mul : ∀ γ η : G, src γ = rng η → src (mul γ η) = src η
  rng_mul : ∀ γ η : G, src γ = rng η → rng (mul γ η) = rng γ
  mul_assoc : ∀ α β γ : G, src α = rng β → src β = rng γ →
    mul (mul α β) γ = mul α (mul β γ)
  mul_src : ∀ γ : G, mul γ (src γ) = γ
  rng_mul_self : ∀ γ : G, mul (rng γ) γ = γ
  src_inv : ∀ γ : G, src (inv γ) = rng γ
  rng_inv : ∀ γ : G, rng (inv γ) = src γ
  mul_inv : ∀ γ : G, mul γ (inv γ) = rng γ
  inv_mul : ∀ γ : G, mul (inv γ) γ = src γ
  continuousOn_mul :
    ContinuousOn (fun p : G × G => mul p.1 p.2) {p : G × G | src p.1 = rng p.2}
  continuous_inv : Continuous inv
  isLocalHomeomorph_src : IsLocalHomeomorph (Set.rangeFactorization src)

/-- Continuous compactly supported complex-valued functions `C_c(G)` on `G`. -/
abbrev Cc (G : Type*) [TopologicalSpace G] : Type _ :=
  {f : G → ℂ // Continuous f ∧ HasCompactSupport f}

/-- The source fiber `G_u = {γ ∈ G | src γ = u}` over a unit `u ∈ G^(0)`. -/
abbrev SourceFiber {G : Type*} [TopologicalSpace G] (𝒢 : EtaleGroupoid G)
    (u : Set.range 𝒢.src) : Type _ :=
  {γ : G // 𝒢.src γ = u.1}

/-- The fiber Hilbert space `ℓ²(G_u)` over a unit `u ∈ G^(0)`. -/
abbrev FiberHilbert {G : Type*} [TopologicalSpace G] (𝒢 : EtaleGroupoid G)
    (u : Set.range 𝒢.src) : Type _ :=
  lp (fun _ : SourceFiber 𝒢 u => ℂ) 2

/-- The ambient `C*`-algebra `∏^b_{u ∈ G^(0)} B(ℓ²(G_u))` endowed with the supremum norm
`‖a‖_red = sup_{u ∈ G^(0)} ‖a_u‖`. -/
abbrev RedAmbient {G : Type*} [TopologicalSpace G] (𝒢 : EtaleGroupoid G) : Type _ :=
  lp (fun u : Set.range 𝒢.src => FiberHilbert 𝒢 u →L[ℂ] FiberHilbert 𝒢 u) ⊤

/-- The operator family `A ∈ RedAmbient 𝒢` is the left regular representation `λ(s)` of
`s ∈ C_c(G)`, acting on each `ℓ²(G_u)` by `(λ_u(s) ξ)(γ) = ∑_{η ∈ G_u} s(γ η⁻¹) ξ(η)`. -/
def IsLeftRegOp {G : Type*} [TopologicalSpace G] (𝒢 : EtaleGroupoid G)
    (s : Cc G) (A : RedAmbient 𝒢) : Prop :=
  ∀ (u : Set.range 𝒢.src) (ξ : FiberHilbert 𝒢 u) (γ : SourceFiber 𝒢 u),
    (A u ξ) γ = ∑' η : SourceFiber 𝒢 u, s.1 (𝒢.mul γ.1 (𝒢.inv η.1)) * ξ η

/-- The image `λ(C_c(G))` of `C_c(G)` under the left regular representation. -/
def leftRegRange {G : Type*} [TopologicalSpace G] (𝒢 : EtaleGroupoid G) :
    Set (RedAmbient 𝒢) :=
  {A : RedAmbient 𝒢 | ∃ s : Cc G, IsLeftRegOp 𝒢 s A}

/-- The reduced groupoid `C*`-algebra `C*_red(G)`, realized as the norm closure of `λ(C_c(G))`
inside `∏^b_{u ∈ G^(0)} B(ℓ²(G_u))`. -/
def reducedCStar {G : Type*} [TopologicalSpace G] (𝒢 : EtaleGroupoid G) :
    Set (RedAmbient 𝒢) :=
  closure (leftRegRange 𝒢)

/-- Renault's canonical evaluation map `j : C*_red(G) → C_0(G)` extending the identity on
`C_c(G)`, defined by `j(a)(γ) = (a_{src γ} δ_{src γ})(γ)`. -/
noncomputable def jEval {G : Type*} [TopologicalSpace G] (𝒢 : EtaleGroupoid G)
    (a : RedAmbient 𝒢) (γ : G) : ℂ :=
  (a ⟨𝒢.src γ, ⟨γ, rfl⟩⟩
    (@lp.single _ (fun _ : SourceFiber 𝒢 ⟨𝒢.src γ, ⟨γ, rfl⟩⟩ => ℂ) _
      (Classical.decEq _) 2 ⟨𝒢.src γ, 𝒢.src_src γ⟩ (1 : ℂ))) ⟨γ, rfl⟩

/-- The closed support `supp(a) = closure {γ ∈ G | j(a)(γ) ≠ 0}` of `a ∈ C*_red(G)`. -/
def elemSupport {G : Type*} [TopologicalSpace G] (𝒢 : EtaleGroupoid G)
    (a : RedAmbient 𝒢) : Set G :=
  tsupport (jEval 𝒢 a)

theorem main :
    ∀ (G : Type) [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G]
      [SecondCountableTopology G] (𝒢 : EtaleGroupoid G)
      (a : RedAmbient 𝒢), a ∈ reducedCStar 𝒢 →
      ∀ ε : ℝ, 0 < ε →
        ∃ (s : Cc G) (A : RedAmbient 𝒢),
          IsLeftRegOp 𝒢 s A ∧ ‖a - A‖ < ε ∧ tsupport s.1 ⊆ elemSupport 𝒢 a := by
  sorry

end OMA.S_mo_134030
