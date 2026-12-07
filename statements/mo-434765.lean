import Mathlib

/-!
# Positive radial function with compactly supported Fourier transform

Source: https://mathoverflow.net/questions/434765

Let `G` be a connected non-compact real semisimple Lie group with finite center, `K` a maximal
compact subgroup, and `G = K A N` an Iwasawa decomposition with maximal abelian subspace `𝔞 ⊆ 𝔭`,
positive restricted root subalgebra `𝔫` (determined by a regular element `H₀ ∈ 𝔞`), half-sum of
positive restricted roots `ρ ∈ 𝔞*`, and Iwasawa projection `H : G → 𝔞`. For `r ∈ 𝔞*`, let
`φ_r(g) = ∫_{k ∈ K} exp((i r - ρ)(H(g k))) dμ_K` be the associated Harish-Chandra elementary
spherical function, and for a radial (bi-`K`-invariant) function `f : G → ℝ` let
`f̂(r) = ∫_{g ∈ G} f(g) φ_r(g) dμ_G` be its spherical Fourier transform. Given a left-invariant
proper metric on `G` with identity `ε`-ball `B(ε)`, the problem asks whether there exist `C > 0`
and `ε₀ > 0` such that for every `ε ∈ (0, ε₀)` there is an integrable radial function `h : G → ℝ`
satisfying `1_{B(ε)}(g) < h(g)` for all `g ∈ G`, `‖h‖_{L¹(G)} ≤ C · vol_G(B(ε))`, and having smooth
compactly supported spherical Fourier transform `ĥ` on `𝔞*`.
-/

open scoped Manifold Topology
open MeasureTheory

namespace OMA.S_mo_434765

/-- A subgroup `K` of a topological group `G` is a maximal compact subgroup if `K` is compact and
no strictly larger subgroup of `G` is compact. -/
def IsMaximalCompactSubgroup {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) : Prop :=
  IsCompact (K : Set G) ∧ ∀ L : Subgroup G, IsCompact (L : Set G) → K ≤ L → L = K

/-- A real-valued function `f` on `G` is radial (bi-`K`-invariant) if `f(k₁ g k₂) = f(g)` for all
`k₁, k₂ ∈ K` and `g ∈ G`. -/
def IsRadial {G : Type*} [Group G] (K : Subgroup G) (f : G → ℝ) : Prop :=
  ∀ (k₁ k₂ : K) (g : G), f ((k₁ : G) * g * (k₂ : G)) = f g

/-- Smoothness (`C^∞`) of a complex-valued function on a finite-dimensional real vector space `V`
(characterized independently of norm choice by smoothness in linear coordinates). -/
def IsSmoothMap {V : Type*} [AddCommGroup V] [Module ℝ V] (F : V → ℂ) : Prop :=
  ∀ (n : ℕ) (e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] V), ContDiff ℝ ⊤ (F ∘ e)

/-- The weight space `𝔤_α = {Y ∈ 𝔤 | ∀ X ∈ 𝔞, [X, Y] = α(X) • Y}` of a real Lie algebra `𝔤`
with respect to a subspace `𝔞` and a linear functional `α ∈ 𝔞*`. -/
def restrictedWeightSpace {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (𝔞 : Submodule ℝ 𝔤) (α : Module.Dual ℝ 𝔞) : Submodule ℝ 𝔤 where
  carrier := {Y : 𝔤 | ∀ X : 𝔞, ⁅(X : 𝔤), Y⁆ = α X • Y}
  add_mem' {Y Z} hY hZ X :=
    (lie_add (X : 𝔤) Y Z).trans
      ((congrArg₂ (· + ·) (hY X) (hZ X)).trans (smul_add (α X) Y Z).symm)
  zero_mem' X := (lie_zero (X : 𝔤)).trans (smul_zero (α X)).symm
  smul_mem' c {Y} hY X :=
    (lie_smul c (X : 𝔤) Y).trans ((congrArg (c • ·) (hY X)).trans (smul_comm c (α X) Y))

/-- A linear functional `α ∈ 𝔞*` is a restricted root of `(𝔤, 𝔞)` if `α ≠ 0` and `𝔤_α ≠ ⊥`. -/
def IsRestrictedRoot {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (𝔞 : Submodule ℝ 𝔤) (α : Module.Dual ℝ 𝔞) : Prop :=
  α ≠ 0 ∧ restrictedWeightSpace 𝔞 α ≠ ⊥

/-- For `X ∈ 𝔤` normalizing a Lie subalgebra `𝔫 ≤ 𝔤`, the restricted adjoint endomorphism
`ad(X)|_𝔫 : 𝔫 →ₗ[ℝ] 𝔫`. -/
def restrictedAd {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (𝔫 : LieSubalgebra ℝ 𝔤) (X : 𝔤) (hX : ∀ Y ∈ 𝔫, ⁅X, Y⁆ ∈ 𝔫) : 𝔫 →ₗ[ℝ] 𝔫 where
  toFun Y := ⟨⁅X, (Y : 𝔤)⁆, hX Y.1 Y.2⟩
  map_add' Y Z := Subtype.ext (lie_add X Y.1 Z.1)
  map_smul' c Y := Subtype.ext (lie_smul c X Y.1)

/-- The half-sum `ρ ∈ 𝔞*` of positive restricted roots (counted with multiplicity), given by
`ρ(X) = (1 / 2) · tr(ad(X)|_𝔫)`. -/
noncomputable def halfSumPosRoots {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (𝔞 : Submodule ℝ 𝔤) (𝔫 : LieSubalgebra ℝ 𝔤)
    (hstab : ∀ X : 𝔞, ∀ Y ∈ 𝔫, ⁅(X : 𝔤), Y⁆ ∈ 𝔫) : Module.Dual ℝ 𝔞 where
  toFun X := (1 / 2 : ℝ) * LinearMap.trace ℝ 𝔫 (restrictedAd 𝔫 (X : 𝔤) (hstab X))
  map_add' X Y :=
    have hEq : restrictedAd 𝔫 ((X + Y : 𝔞) : 𝔤) (hstab (X + Y)) =
        restrictedAd 𝔫 (X : 𝔤) (hstab X) + restrictedAd 𝔫 (Y : 𝔤) (hstab Y) :=
      LinearMap.ext fun Z => Subtype.ext (add_lie (X : 𝔤) (Y : 𝔤) Z.1)
    (congrArg ((1 / 2 : ℝ) * LinearMap.trace ℝ 𝔫 ·) hEq).trans
      ((congrArg ((1 / 2 : ℝ) * ·)
        (map_add (LinearMap.trace ℝ 𝔫)
          (restrictedAd 𝔫 (X : 𝔤) (hstab X))
          (restrictedAd 𝔫 (Y : 𝔤) (hstab Y)))).trans
        (mul_add (1 / 2 : ℝ) _ _))
  map_smul' c X :=
    have hEq : restrictedAd 𝔫 ((c • X : 𝔞) : 𝔤) (hstab (c • X)) =
        c • restrictedAd 𝔫 (X : 𝔤) (hstab X) :=
      LinearMap.ext fun Z => Subtype.ext (smul_lie c (X : 𝔤) Z.1)
    (congrArg ((1 / 2 : ℝ) * LinearMap.trace ℝ 𝔫 ·) hEq).trans
      ((congrArg ((1 / 2 : ℝ) * ·)
        (map_smul (LinearMap.trace ℝ 𝔫) c (restrictedAd 𝔫 (X : 𝔤) (hstab X)))).trans
        (mul_left_comm (1 / 2 : ℝ) c _))

/-- Lie algebra and Iwasawa decomposition `G = K A N` for a `d`-dimensional real semisimple Lie
group `G`, consisting of its `d`-dimensional real Lie algebra `𝔤`, smooth exponential map `expG`
(a local homeomorphism at `0` intertwining the adjoint action `Ad` with the Lie bracket), Cartan
involution `θ` with positive-definite Cartan-Killing form `-B(X, θ X)`, maximal compact subgroup
`K` with Lie algebra `𝔨 = {X | θ X = X}`, maximal abelian subspace `𝔞` of `𝔭 = {X | θ X = -X}`,
positive restricted root subalgebra `𝔫` determined by a regular element `H₀ ∈ 𝔞` and corresponding
closed subgroup `N` normalized by `A = expG(𝔞)`, and the Iwasawa homeomorphism `K × 𝔞 × N ≃ₜ G`
given by `(k, X, n) ↦ k · expG(X) · n`. -/
structure SemisimpleIwasawaData (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ⊤ G] where
  𝔤 : Type
  [instLieRing : LieRing 𝔤]
  [instLieAlgebra : LieAlgebra ℝ 𝔤]
  [instFiniteDimensional : FiniteDimensional ℝ 𝔤]
  [instTopSpace : TopologicalSpace 𝔤]
  [instIsTopAddGroup : IsTopologicalAddGroup 𝔤]
  [instContinuousSMul : ContinuousSMul ℝ 𝔤]
  [instT2Space : T2Space 𝔤]
  finrank_eq : Module.finrank ℝ 𝔤 = d
  expG : 𝔤 → G
  smooth_expG : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] 𝔤, ContMDiff (𝓡 d) (𝓡 d) ⊤ (expG ∘ e)
  expG_zero : expG 0 = 1
  expG_add_smul : ∀ (s t : ℝ) (X : 𝔤), expG ((s + t) • X) = expG (s • X) * expG (t • X)
  expG_localHomeo : ∃ (U : Set 𝔤) (V : Set G),
    IsOpen U ∧ (0 : 𝔤) ∈ U ∧ IsOpen V ∧ (1 : G) ∈ V ∧ Set.BijOn expG U V
  Ad : G → (𝔤 ≃ₗ⁅ℝ⁆ 𝔤)
  Ad_mul : ∀ g₁ g₂ : G, Ad (g₁ * g₂) = (Ad g₂).trans (Ad g₁)
  Ad_expG_comm : ∀ (g : G) (X : 𝔤), g * expG X * g⁻¹ = expG (Ad g X)
  hasDerivAt_Ad : ∀ X Y : 𝔤, HasDerivAt (fun t : ℝ => Ad (expG (t • X)) Y) ⁅X, Y⁆ 0
  θ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤
  θ_involutive : Function.Involutive θ
  killing_pos : ∀ X : 𝔤, X ≠ 0 → 0 < -LieModule.traceForm ℝ 𝔤 𝔤 X (θ X)
  K : Subgroup G
  isMaximalCompact_K : IsMaximalCompactSubgroup K
  mem_k_iff : ∀ X : 𝔤, θ X = X ↔ ∀ t : ℝ, expG (t • X) ∈ K
  𝔞 : Submodule ℝ 𝔤
  𝔞_le_p : ∀ X ∈ 𝔞, θ X = -X
  𝔞_abelian : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, ⁅X, Y⁆ = 0
  𝔞_maximal : ∀ Z : 𝔤, θ Z = -Z → (∀ X ∈ 𝔞, ⁅X, Z⁆ = 0) → Z ∈ 𝔞
  expG_add_𝔞 : ∀ X Y : 𝔞, expG ((X : 𝔤) + (Y : 𝔤)) = expG (X : 𝔤) * expG (Y : 𝔤)
  H₀ : 𝔞
  H₀_regular : ∀ α : Module.Dual ℝ 𝔞, IsRestrictedRoot 𝔞 α → α H₀ ≠ 0
  𝔫 : LieSubalgebra ℝ 𝔤
  𝔫_eq : 𝔫.toSubmodule = ⨆ (α : Module.Dual ℝ 𝔞) (_ : IsRestrictedRoot 𝔞 α ∧ 0 < α H₀),
    restrictedWeightSpace 𝔞 α
  𝔞_normalizes_𝔫 : ∀ X : 𝔞, ∀ Y ∈ 𝔫, ⁅(X : 𝔤), Y⁆ ∈ 𝔫
  N : Subgroup G
  isClosed_N : IsClosed (N : Set G)
  mem_𝔫_iff : ∀ Y : 𝔤, Y ∈ 𝔫 ↔ ∀ t : ℝ, expG (t • Y) ∈ N
  A_normalizes_N : ∀ (X : 𝔞) (n : G), n ∈ N →
    expG (X : 𝔤) * n * (expG (X : 𝔤))⁻¹ ∈ N
  iwasawaEquiv : (K × 𝔞 × N) ≃ₜ G
  iwasawaEquiv_apply : ∀ (k : K) (X : 𝔞) (n : N),
    iwasawaEquiv (k, X, n) = (k : G) * expG (X : 𝔤) * (n : G)

instance {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ⊤ G]
    (D : SemisimpleIwasawaData d G) : LieRing D.𝔤 := D.instLieRing

instance {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ⊤ G]
    (D : SemisimpleIwasawaData d G) : LieAlgebra ℝ D.𝔤 := D.instLieAlgebra

instance {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ⊤ G]
    (D : SemisimpleIwasawaData d G) : FiniteDimensional ℝ D.𝔤 := D.instFiniteDimensional

instance {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ⊤ G]
    (D : SemisimpleIwasawaData d G) : TopologicalSpace D.𝔤 := D.instTopSpace

instance {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ⊤ G]
    (D : SemisimpleIwasawaData d G) : IsTopologicalAddGroup D.𝔤 := D.instIsTopAddGroup

instance {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ⊤ G]
    (D : SemisimpleIwasawaData d G) : ContinuousSMul ℝ D.𝔤 := D.instContinuousSMul

instance {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ⊤ G]
    (D : SemisimpleIwasawaData d G) : T2Space D.𝔤 := D.instT2Space

/-- The Iwasawa projection `H : G → 𝔞` determined by `g ∈ K · expG(H(g)) · N`. -/
noncomputable def SemisimpleIwasawaData.projH {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ⊤ G]
    (D : SemisimpleIwasawaData d G) (g : G) : D.𝔞 :=
  (D.iwasawaEquiv.symm g).2.1

/-- The half-sum `ρ ∈ 𝔞*` of positive restricted roots counted with multiplicity. -/
noncomputable def SemisimpleIwasawaData.ρ {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ⊤ G]
    (D : SemisimpleIwasawaData d G) : Module.Dual ℝ D.𝔞 :=
  halfSumPosRoots D.𝔞 D.𝔫 D.𝔞_normalizes_𝔫

/-- Harish-Chandra's elementary spherical function
`φ_r(g) = ∫_{k ∈ K} exp((i r(H(g k)) - ρ(H(g k)))) dμ_K` associated to `r ∈ 𝔞*`. -/
noncomputable def sphericalFunction {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ⊤ G]
    (D : SemisimpleIwasawaData d G)
    [MeasurableSpace D.K] (μ_K : Measure D.K)
    (r : Module.Dual ℝ D.𝔞) (g : G) : ℂ :=
  ∫ k : D.K,
    Complex.exp
      ((r (D.projH (g * (k : G))) : ℂ) * Complex.I -
        (D.ρ (D.projH (g * (k : G))) : ℂ)) ∂μ_K

/-- The spherical Fourier transform `f̂(r) = ∫_{g ∈ G} f(g) φ_r(g) dμ_G` of `f : G → ℝ` at
`r ∈ 𝔞*`. -/
noncomputable def sphericalFourierTransform {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ⊤ G]
    (D : SemisimpleIwasawaData d G)
    [MeasurableSpace G] (μ_G : Measure G)
    [MeasurableSpace D.K] (μ_K : Measure D.K)
    (f : G → ℝ) (r : Module.Dual ℝ D.𝔞) : ℂ :=
  ∫ g : G, (f g : ℂ) * sphericalFunction D μ_K r g ∂μ_G

/-- Compact support of a complex-valued function on `𝔞*` with respect to the canonical Hausdorff
real vector space topology on the finite-dimensional dual `𝔞*`. -/
def HasCompactSupportOnDual {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : Module.Dual ℝ V → ℂ) : Prop :=
  @HasCompactSupport (Module.Dual ℝ V) ℂ (moduleTopology ℝ (Module.Dual ℝ V)) _ F

theorem main :
    ∀ (d : ℕ) (G : Type) [Group G] [MetricSpace G] [ProperSpace G]
      [IsTopologicalGroup G] [ConnectedSpace G] [NoncompactSpace G]
      [Finite (Subgroup.center G)]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ⊤ G]
      (_hLeftInv : ∀ x y z : G, dist (x * y) (x * z) = dist y z)
      (D : SemisimpleIwasawaData d G)
      [MeasurableSpace G] [BorelSpace G] (μ_G : Measure G) [μ_G.IsHaarMeasure]
      [MeasurableSpace D.K] [BorelSpace D.K] (μ_K : Measure D.K)
      [μ_K.IsHaarMeasure] [IsProbabilityMeasure μ_K],
      ∃ C : ℝ, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε : ℝ, ε ∈ Set.Ioo 0 ε₀ →
          ∃ h : G → ℝ,
            IsRadial D.K h ∧
            (∀ g : G, (Metric.ball (1 : G) ε).indicator (1 : G → ℝ) g < h g) ∧
            Integrable h μ_G ∧
            (∫ g : G, |h g| ∂μ_G) ≤ C * (μ_G (Metric.ball (1 : G) ε)).toReal ∧
            IsSmoothMap (sphericalFourierTransform D μ_G μ_K h) ∧
            HasCompactSupportOnDual (sphericalFourierTransform D μ_G μ_K h) := by
  sorry

end OMA.S_mo_434765
