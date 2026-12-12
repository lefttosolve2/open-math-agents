import Mathlib

/-!
# MathOverflow 391013: Compact induction of smooth modules over Hecke algebras

Source: https://mathoverflow.net/questions/391013

Let `G` be a locally profinite group (locally compact, Hausdorff, totally disconnected topological
group), `H` a closed subgroup of `G`, and `μG`, `μH` left Haar measures on `G` and `H`.
Let `ℋ(G)` and `ℋ(H)` denote the Hecke algebras of locally constant, compactly supported
`ℂ`-valued functions under convolution with respect to `μG` and `μH`.

With the right `ℋ(H)`-action on `ℋ(G)` given in the question by
`(R(φ) f)(g) = ∫ h, φ h * f (h * g) ∂μH`,
and the smooth left `ℋ(H)`-module structure on a smooth `ℂ`-representation `(σ, W)` of `H`,
the explicit correspondence `Φ(f ⊗ w)(g) = ∫ h, f (h * g) • σ h⁻¹ w ∂μH` defines the canonical
`G`- and `ℋ(G)`-equivariant (and functorial in `σ`) isomorphism
`ℋ(G) ⊗_{ℋ(H), R} σ ≃ c-Ind_H^G(Δ_H ⊗ σ)`,
where `Δ_H = MeasureTheory.Measure.modularCharacter` is the modular character of `H` (satisfying
`∫ h, ψ (h * a) ∂μH = Δ_H a * ∫ h, ψ h ∂μH`). Equivalently, twisting `σ` by `Δ_H⁻¹` yields
`ℋ(G) ⊗_{ℋ(H), R} (Δ_H⁻¹ ⊗ σ) ≃ c-Ind_H^G(σ)`, and when `H` is unimodular (`Δ_H = 1`) this
reduces directly to `ℋ(G) ⊗_{ℋ(H), R} σ ≃ c-Ind_H^G(σ)`.
-/

universe u

open MeasureTheory
open scoped TensorProduct NNReal

namespace OMA.S_mo_391013

/-- A function `f : G → ℂ` is in the Hecke space if it is locally constant and compactly
supported. -/
def IsHeckeFun {G : Type u} [TopologicalSpace G] (f : G → ℂ) : Prop :=
  IsLocallyConstant f ∧ HasCompactSupport f

/-- The `ℂ`-vector space `ℋ(G)` of locally constant, compactly supported `ℂ`-valued functions
on `G`. -/
def heckeSubmodule (G : Type u) [TopologicalSpace G] : Submodule ℂ (G → ℂ) where
  carrier := { f | IsHeckeFun f }
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  smul_mem' c _ ha := ⟨ha.1.comp (fun z : ℂ => c • z), ha.2.smul_left (f := fun _ => c)⟩

/-- Type abbreviation for the Hecke space `ℋ(G)`. -/
abbrev HeckeSpace (G : Type u) [TopologicalSpace G] := ↥(heckeSubmodule G)

/-- Convolution of `f₁, f₂ : G → ℂ` with respect to a left Haar measure `μ`. -/
noncomputable def convFun {G : Type u} [Group G] [MeasurableSpace G]
    (μ : Measure G) (f₁ f₂ : G → ℂ) (x : G) : ℂ :=
  ∫ y, f₁ y * f₂ (y⁻¹ * x) ∂μ

/-- Normalized indicator `μ(K)⁻¹ • 1_{gK}` of a left coset of an open subgroup `K`. -/
noncomputable def idempFun {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (K : OpenSubgroup G) (g : G) : G → ℂ :=
  Set.indicator ((fun k : G => g * k) '' (K : Set G)) (fun _ => ((μ (K : Set G)).toReal : ℂ)⁻¹)

/-- The right action `(R(φ) f)(g) = ∫_H φ(h) f(h g) dμ_H(h)` of `ℋ(H)` on `ℋ(G)`. -/
noncomputable def rightActFun {G : Type u} [Group G] (H : Subgroup G)
    [MeasurableSpace H] (μH : Measure H) (φ : H → ℂ) (f : G → ℂ) (g : G) : ℂ :=
  ∫ h : H, φ h * f ((h : G) * g) ∂μH

/-- Right translation `(ρ(g₀) f)(x) = f(x g₀)`, giving a left action of `G`. -/
def rightTransFun {G : Type u} [Group G] {V : Type*} (g₀ : G) (f : G → V) (x : G) : V :=
  f (x * g₀)

/-- Left `ℋ(G)`-action on `ℋ(G)` induced by right translation:
`(ψ • f)(x) = ∫_G ψ(g₀) f(x g₀) dμ_G(g₀)`. -/
noncomputable def leftHeckeFun {G : Type u} [Group G] [MeasurableSpace G]
    (μG : Measure G) (ψ f : G → ℂ) (x : G) : ℂ :=
  ∫ g₀, ψ g₀ * f (x * g₀) ∂μG

/-- A `ℂ`-representation `σ` of `H` is smooth if every vector is stabilized by an open subgroup
of `H` (equivalently, a compact open subgroup when `H` is locally profinite). -/
def IsSmoothRep {H : Type u} [Group H] [TopologicalSpace H]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W) : Prop :=
  ∀ w : W, ∃ K : OpenSubgroup H, ∀ k ∈ K, σ k w = w

/-- Coset-sum Haar integral relation for a locally constant, compactly supported function
`ψ : H → W` into an arbitrary `ℂ`-vector space `W` (no topology required on `W`). -/
def HasHaarIntegral {H : Type u} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    (μH : Measure H) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ψ : H → W) (v : W) : Prop :=
  ∃ (K : OpenSubgroup H) (S : Finset H),
    IsCompact (K : Set H) ∧
    (∀ h : H, ∀ k ∈ K, ψ (h * k) = ψ h) ∧
    (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁⁻¹ * s₂ ∈ K → s₁ = s₂) ∧
    (∀ h : H, ψ h ≠ 0 → ∃ s ∈ S, s⁻¹ * h ∈ K) ∧
    v = ∑ s ∈ S, ((μH (K : Set H)).toReal : ℂ) • ψ s

/-- The modular character of `H` cast to `ℂ`. -/
noncomputable def modCharC {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] (h : H) : ℂ :=
  ((Measure.modularCharacter h : ℝ) : ℂ)

/-- Twist of a representation `σ` of `H` by the modular character `Δ_H` of `H`. -/
noncomputable def twistModChar {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H]
    {W : Type u} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ H W) : Representation ℂ H W where
  toFun h := modCharC h • σ h
  map_one' := Eq.trans (congrArg (fun c : ℝ≥0 => ((c : ℝ) : ℂ) • σ 1)
    (map_one Measure.modularCharacter))
    (Eq.trans (congrArg (fun c : ℝ => (c : ℂ) • σ 1) NNReal.coe_one)
      (Eq.trans (congrArg (fun c : ℂ => c • σ 1) Complex.ofReal_one)
        (Eq.trans (one_smul ℂ (σ 1)) (map_one σ))))
  map_mul' a b := LinearMap.ext fun w =>
    Eq.trans (congrArg (fun c : ℝ≥0 => ((c : ℝ) : ℂ) • σ (a * b) w)
      (map_mul Measure.modularCharacter a b))
      (Eq.trans (congrArg (fun c : ℝ => (c : ℂ) • σ (a * b) w) (NNReal.coe_mul _ _))
        (Eq.trans (congrArg (fun c : ℂ => c • σ (a * b) w) (Complex.ofReal_mul _ _))
          (Eq.trans (congrArg (fun u : W => (modCharC a * modCharC b) • u)
            (congrFun (congrArg DFunLike.coe (map_mul σ a b)) w))
            (Eq.trans (mul_smul (modCharC a) (modCharC b) (σ a (σ b w)))
              (congrArg (fun u : W => modCharC a • u)
                ((σ a).map_smul (modCharC b) (σ b w)).symm)))))

/-- Twist of a representation `σ` of `H` by the inverse modular character `Δ_H⁻¹` of `H`. -/
noncomputable def twistInvModChar {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H]
    {W : Type u} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ H W) : Representation ℂ H W where
  toFun h := (modCharC h)⁻¹ • σ h
  map_one' := Eq.trans (congrArg (fun c : ℝ≥0 => (((c : ℝ) : ℂ)⁻¹) • σ 1)
    (map_one Measure.modularCharacter))
    (Eq.trans (congrArg (fun c : ℝ => ((c : ℂ)⁻¹) • σ 1) NNReal.coe_one)
      (Eq.trans (congrArg (fun c : ℂ => c⁻¹ • σ 1) Complex.ofReal_one)
        (Eq.trans (congrArg (fun c : ℂ => c • σ 1) inv_one)
          (Eq.trans (one_smul ℂ (σ 1)) (map_one σ)))))
  map_mul' a b := LinearMap.ext fun w =>
    Eq.trans (congrArg (fun c : ℝ≥0 => (((c : ℝ) : ℂ)⁻¹) • σ (a * b) w)
      (map_mul Measure.modularCharacter a b))
      (Eq.trans (congrArg (fun c : ℝ => ((c : ℂ)⁻¹) • σ (a * b) w) (NNReal.coe_mul _ _))
        (Eq.trans (congrArg (fun c : ℂ => c⁻¹ • σ (a * b) w) (Complex.ofReal_mul _ _))
          (Eq.trans (congrArg (fun c : ℂ => c • σ (a * b) w) (mul_inv _ _))
            (Eq.trans (congrArg (fun u : W => ((modCharC a)⁻¹ * (modCharC b)⁻¹) • u)
              (congrFun (congrArg DFunLike.coe (map_mul σ a b)) w))
              (Eq.trans (mul_smul (modCharC a)⁻¹ (modCharC b)⁻¹ (σ a (σ b w)))
                (congrArg (fun u : W => (modCharC a)⁻¹ • u)
                  ((σ a).map_smul (modCharC b)⁻¹ (σ b w)).symm))))))

/-- Quotient projection `G → H \ G` onto right cosets of `H`. -/
def rightCosetProj {G : Type u} [Group G] (H : Subgroup G) :
    G → Quotient (MulAction.orbitRel H G) :=
  Quotient.mk (MulAction.orbitRel H G)

/-- Membership predicate for the compactly induced representation `c-Ind_H^G(σ')`. -/
def IsCIndFun {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G)
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ' : Representation ℂ H W)
    (F : G → W) : Prop :=
  (∀ (h : H) (g : G), F ((h : G) * g) = σ' h (F g)) ∧
  (∃ K : OpenSubgroup G, ∀ (g k : G), k ∈ K → F (g * k) = F g) ∧
  IsCompact (rightCosetProj H '' Function.support F)

/-- Underlying type of the compactly induced representation `c-Ind_H^G(σ')`. -/
abbrev CIndSpace {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G)
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ' : Representation ℂ H W) :=
  { F : G → W // IsCIndFun H σ' F }

/-- Quotient of a `ℂ`-tensor product `M ⊗[ℂ] W` by the submodule generated by `S`. -/
abbrev TensorSpanQuot {M W : Type u} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup W] [Module ℂ W] (S : Set (M ⊗[ℂ] W)) :=
  (M ⊗[ℂ] W) ⧸ Submodule.span ℂ S

/-- Generating set of balanced relations defining `ℋ(G) ⊗_{ℋ(H), R} W`. -/
def heckeRelSet {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G)
    [MeasurableSpace H] (μH : Measure H)
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W) :
    Set (HeckeSpace G ⊗[ℂ] W) :=
  { t | ∃ (φ : HeckeSpace H) (f f' : HeckeSpace G) (w w' : W),
      f'.1 = rightActFun H μH φ.1 f.1 ∧
      HasHaarIntegral μH (fun h => φ.1 h • σ h w) w' ∧
      t = f' ⊗ₜ[ℂ] w - f ⊗ₜ[ℂ] w' }

/-- The balanced relation submodule defining `ℋ(G) ⊗_{ℋ(H), R} W` over the non-unital ring
`ℋ(H)`. -/
def heckeRelSubmodule {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G)
    [MeasurableSpace H] (μH : Measure H)
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W) :
    Submodule ℂ (HeckeSpace G ⊗[ℂ] W) :=
  Submodule.span ℂ (heckeRelSet H μH σ)

/-- The tensor product `ℋ(G) ⊗_{ℋ(H), R} W`. -/
abbrev HeckeTensor {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G)
    [MeasurableSpace H] (μH : Measure H)
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W) :=
  TensorSpanQuot (heckeRelSet H μH σ)

/-- Main theorem for MathOverflow 391013: explicit isomorphism
`ℋ(G) ⊗_{ℋ(H), R} σ ≃ c-Ind_H^G(Δ_H ⊗ σ)` (and equivalently with `Δ_H⁻¹ ⊗ σ` to `c-Ind_H^G(σ)`),
compatible with the smooth `ℋ(H)`- and `ℋ(G)`-module structures, the `G`-action, and
functoriality in `σ`. -/
theorem main :
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [MeasurableSpace G] [BorelSpace G]
      (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
      [MeasurableSpace H] [BorelSpace H]
      (μG : Measure G) [Measure.IsHaarMeasure μG]
      (μH : Measure H) [Measure.IsHaarMeasure μH]
      {W : Type u} [AddCommGroup W] [Module ℂ W]
      (σ : Representation ℂ H W),
      IsSmoothRep σ →
      -- (1) Convolution makes ℋ(H) and ℋ(G) associative non-unital ℂ-algebras, and
      --     HasHaarIntegral agrees with the Bochner integral on ℂ.
      (∀ f₁ f₂ : HeckeSpace G, IsHeckeFun (convFun μG f₁.1 f₂.1)) ∧
      (∀ f₁ f₂ f₃ : HeckeSpace G,
        convFun μG (convFun μG f₁.1 f₂.1) f₃.1 = convFun μG f₁.1 (convFun μG f₂.1 f₃.1)) ∧
      (∀ φ₁ φ₂ : HeckeSpace H, IsHeckeFun (convFun μH φ₁.1 φ₂.1)) ∧
      (∀ φ₁ φ₂ φ₃ : HeckeSpace H,
        convFun μH (convFun μH φ₁.1 φ₂.1) φ₃.1 = convFun μH φ₁.1 (convFun μH φ₂.1 φ₃.1)) ∧
      (∀ φ : HeckeSpace H, HasHaarIntegral μH φ.1 (∫ h, φ.1 h ∂μH)) ∧
      -- (2) Smooth left ℋ(H)-module structure on W via HasHaarIntegral.
      (∀ (φ : HeckeSpace H) (w : W), ∃! w' : W, HasHaarIntegral μH (fun h => φ.1 h • σ h w) w') ∧
      (∀ (φ₁ φ₂ : HeckeSpace H) (w w₂ w₁₂ : W),
        HasHaarIntegral μH (fun h => φ₂.1 h • σ h w) w₂ →
        HasHaarIntegral μH (fun h => φ₁.1 h • σ h w₂) w₁₂ →
        HasHaarIntegral μH (fun h => convFun μH φ₁.1 φ₂.1 h • σ h w) w₁₂) ∧
      (∀ w : W, ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧
        HasHaarIntegral μH (fun h => idempFun μH K 1 h • σ h w) w) ∧
      -- (3) Smooth right ℋ(H)-module structure R and smooth left G/ℋ(G)-action on ℋ(G).
      (∀ (φ : HeckeSpace H) (f : HeckeSpace G), IsHeckeFun (rightActFun H μH φ.1 f.1)) ∧
      (∀ (φ₁ φ₂ : HeckeSpace H) (f : HeckeSpace G),
        rightActFun H μH (convFun μH φ₁.1 φ₂.1) f.1 =
          rightActFun H μH φ₂.1 (rightActFun H μH φ₁.1 f.1)) ∧
      (∀ f : HeckeSpace G, ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧
        rightActFun H μH (idempFun μH K 1) f.1 = f.1) ∧
      (∀ (ψ f : HeckeSpace G), IsHeckeFun (leftHeckeFun μG ψ.1 f.1)) ∧
      (∀ (ψ₁ ψ₂ f : HeckeSpace G),
        leftHeckeFun μG (convFun μG ψ₁.1 ψ₂.1) f.1 =
          leftHeckeFun μG ψ₁.1 (leftHeckeFun μG ψ₂.1 f.1)) ∧
      (∀ f : HeckeSpace G, ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
        leftHeckeFun μG (idempFun μG K 1) f.1 = f.1) ∧
      (∀ (φ : HeckeSpace H) (ψ f : HeckeSpace G),
        rightActFun H μH φ.1 (leftHeckeFun μG ψ.1 f.1) =
          leftHeckeFun μG ψ.1 (rightActFun H μH φ.1 f.1)) ∧
      (∀ (g₀ : G) (φ : HeckeSpace H) (f : HeckeSpace G),
        rightActFun H μH φ.1 (rightTransFun g₀ f.1) =
          rightTransFun g₀ (rightActFun H μH φ.1 f.1)) ∧
      -- (4) c-Ind_H^G(Δ_H ⊗ σ) is a ℂ-subspace of G → W preserved by right translation.
      IsCIndFun H (twistModChar σ) (0 : G → W) ∧
      (∀ F₁ F₂ : CIndSpace H (twistModChar σ), IsCIndFun H (twistModChar σ) (F₁.1 + F₂.1)) ∧
      (∀ (c : ℂ) (F : CIndSpace H (twistModChar σ)), IsCIndFun H (twistModChar σ) (c • F.1)) ∧
      (∀ (g₀ : G) (F : CIndSpace H (twistModChar σ)),
        IsCIndFun H (twistModChar σ) (rightTransFun g₀ F.1)) ∧
      -- (5) Unique canonical ℂ-linear, G-equivariant, ℋ(G)-equivariant bijection
      --     Φ : ℋ(G) ⊗_{ℋ(H), R} σ ≃ c-Ind_H^G(Δ_H ⊗ σ) with explicit formula.
      (∃! Φ : HeckeTensor H μH σ → CIndSpace H (twistModChar σ),
        Function.Bijective Φ ∧
        (∀ x y : HeckeTensor H μH σ, (Φ (x + y)).1 = (Φ x).1 + (Φ y).1) ∧
        (∀ (c : ℂ) (x : HeckeTensor H μH σ), (Φ (c • x)).1 = c • (Φ x).1) ∧
        (∀ (f : HeckeSpace G) (w : W) (g : G),
          HasHaarIntegral μH (fun h : H => f.1 ((h : G) * g) • σ h⁻¹ w)
            ((Φ (Submodule.Quotient.mk (f ⊗ₜ[ℂ] w))).1 g)) ∧
        (∀ (g₀ : G) (f : HeckeSpace G) (w : W) (hf' : IsHeckeFun (rightTransFun g₀ f.1)),
          (Φ (Submodule.Quotient.mk (⟨rightTransFun g₀ f.1, hf'⟩ ⊗ₜ[ℂ] w))).1 =
            rightTransFun g₀ (Φ (Submodule.Quotient.mk (f ⊗ₜ[ℂ] w))).1) ∧
        (∀ (ψ f : HeckeSpace G) (w : W) (hf' : IsHeckeFun (leftHeckeFun μG ψ.1 f.1)) (g : G),
          HasHaarIntegral μG
            (fun g₀ => ψ.1 g₀ • (Φ (Submodule.Quotient.mk (f ⊗ₜ[ℂ] w))).1 (g * g₀))
            ((Φ (Submodule.Quotient.mk (⟨leftHeckeFun μG ψ.1 f.1, hf'⟩ ⊗ₜ[ℂ] w))).1 g))) ∧
      -- (6) Equivalent untwisted target c-Ind_H^G(σ) via twisting the source by Δ_H⁻¹.
      (∃ Ψ : HeckeTensor H μH (twistInvModChar σ) → CIndSpace H σ,
        Function.Bijective Ψ ∧
        (∀ x y, (Ψ (x + y)).1 = (Ψ x).1 + (Ψ y).1) ∧
        (∀ (c : ℂ) x, (Ψ (c • x)).1 = c • (Ψ x).1) ∧
        ∀ (f : HeckeSpace G) (w : W) (g : G),
          HasHaarIntegral μH
            (fun h : H => f.1 ((h : G) * g) • (modCharC h • σ h⁻¹ w))
            ((Ψ (Submodule.Quotient.mk (f ⊗ₜ[ℂ] w))).1 g)) ∧
      -- (7) Naturality in σ for any H-equivariant map T : W → W₂.
      (∀ (W₂ : Type u) [AddCommGroup W₂] [Module ℂ W₂]
        (σ₂ : Representation ℂ H W₂) (_hσ₂ : IsSmoothRep σ₂)
        (T : W →ₗ[ℂ] W₂) (_hT : ∀ (h : H) (w : W), T (σ h w) = σ₂ h (T w))
        (Φ₁ : HeckeTensor H μH σ → CIndSpace H (twistModChar σ))
        (Φ₂ : HeckeTensor H μH σ₂ → CIndSpace H (twistModChar σ₂)),
        (∀ f w g, HasHaarIntegral μH (fun h : H => f.1 ((h : G) * g) • σ h⁻¹ w)
          ((Φ₁ (Submodule.Quotient.mk (f ⊗ₜ[ℂ] w))).1 g)) →
        (∀ f w₂ g, HasHaarIntegral μH (fun h : H => f.1 ((h : G) * g) • σ₂ h⁻¹ w₂)
          ((Φ₂ (Submodule.Quotient.mk (f ⊗ₜ[ℂ] w₂))).1 g)) →
        ∀ (f : HeckeSpace G) (w : W) (g : G),
          (Φ₂ (Submodule.Quotient.mk (f ⊗ₜ[ℂ] T w))).1 g =
            T ((Φ₁ (Submodule.Quotient.mk (f ⊗ₜ[ℂ] w))).1 g)) := by
  sorry

end OMA.S_mo_391013
