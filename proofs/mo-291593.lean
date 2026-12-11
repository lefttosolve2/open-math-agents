import OMAStatements.S_mo_291593
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.ProperSpace.Real

namespace Mathoverflow291593

open Real (exp_le_one_iff exp_lt_one_iff exp_le_exp exp_lt_exp exp_nat_mul exp_add exp_sub
  exp_neg exp_mul exp_pos exp_zero exp_log exp_bound one_le_exp add_one_le_exp
  sum_le_exp_of_nonneg continuous_exp tendsto_exp_neg_atTop_nhds_zero tendsto_exp_atTop
  hasDerivAt_exp exp sqrt_le_sqrt sqrt_lt_sqrt sqrt_nonneg sqrt_pos sqrt_sq_eq_abs sqrt_sq
  sq_sqrt sqrt_one lt_sqrt_of_sq_lt continuous_sqrt sqrt log_le_iff_le_exp log_le_log log_exp
  log_mul log_div log_nonneg log cosh_sq_sub_sinh_sq cosh_pos cosh_sub continuous_cosh cosh
  continuous_sinh sinh rpow_le_rpow_of_exponent_le rpow_le_rpow rpow_natCast rpow_add rpow_mul
  rpow_neg rpow_nonneg mul_rpow inv_rpow volume_real_Icc_of_le norm_eq_abs norm_of_nonneg)
open Finset (sum_congr sum_const sum_le_sum_of_subset_of_nonneg sum_le_sum sum_nonneg
  sum_add_distrib sum_sub_distrib sum_eq_zero sum_eq_single sum_insert sum_range_succ
  sum_range_zero sum_biUnion sum_image sum_filter sum_product_right sum_bij mul_sum sum_mul
  prod_const prod_le_prod prod_mul_distrib mem_range mem_filter mem_map mem_biUnion mem_product
  mem_erase mem_insert card_univ card_filter_le card_insert_le inf'_le filter_biUnion
  disjoint_filter_filter)
open ENNReal (ofReal_lt_ofReal_iff ofReal_le_ofReal ofReal_mul ofReal_pos ofReal_prod_of_nonneg
  toReal_ofReal toReal_nonneg toReal_mono toReal_mul ofReal)
open FreeGroup (isReduced_cons_cons isReduced_toWord IsReduced mk_toWord lift_mk of_injective)
open Multiplicative (toAdd ofAdd)
open ContinuousLinearMap (inCoordinates)
open Function (Injective)
open Int (natCast_natAbs natAbs_ne_zero natAbs)
open Filter (eventually_atTop frequently_atTop)
open EuclideanSpace (single)
open Nat (lt_floor_add_one ceil_lt_add_one floor_le le_floor le_ceil lt_succ_of_le succ_le_succ
  one_le_iff_ne_zero one_le_floor_iff)
open Fintype (card_fin card_pi card_prod card_bool equivFin piFinset mem_piFinset)
open List (mem_cons_self mem_cons_of_mem mem_cons cons_ne_nil ne_nil_of_mem length_singleton
  length_cons length_pos_iff ofFn_get get_mem)

/-- Standard `n`-dimensional Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)
lemma mul_le_l {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left h hc
lemma mul_le_r {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
lemma div_le_r {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c :=
  div_le_div_of_nonneg_right h hc

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped Bundle ContDiff ENNReal Topology

/-! ### Section 1: Textbook Riemannian, Cartan-Hadamard, and orbital counting definitions -/

/-- A vector field `X` on a smooth `n`-manifold `M` is `C^∞` smooth as a section of the tangent
bundle. -/
def IsSmoothVectorField (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (X : (x : M) → TangentSpace (𝓡 n) x) : Prop :=
  ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
    (fun x : M => (X x : TangentBundle (𝓡 n) M))

/-- Riemann curvature operator `R(X, Y) Z = ∇_X(∇_Y Z) - ∇_Y(∇_X Z) - ∇_{[X, Y]} Z`. -/
noncomputable def riemannCurvature (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _))
    (X Y Z : (x : M) → TangentSpace (𝓡 n) x) (x : M) : TangentSpace (𝓡 n) x :=
  cov (fun y => cov Z y (Y y)) x (X x) - cov (fun y => cov Z y (X y)) x (Y x) -
    cov Z x (VectorField.mlieBracket (𝓡 n) X Y x)

/-- Metric-compatible and torsion-free (Levi-Civita) connection on the tangent bundle. -/
def IsLeviCivitaConnection (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)) : Prop :=
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  cov.IsMetricCompatible ∧ cov.torsion = 0

/-- The Gram area-squared `‖v‖^2 ‖w‖^2 - ⟪v, w⟫^2` of a pair of tangent vectors `v, w`. -/
noncomputable def planeAreaSq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v w : V) : ℝ :=
  @inner ℝ V _ v v * @inner ℝ V _ w w - (@inner ℝ V _ v w) ^ 2

/-- Nonpositive sectional curvature `K(σ) ≤ 0` on all nondegenerate tangent 2-planes. -/
def HasNonposSectionalCurvature (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)] : Prop :=
  ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _),
    IsLeviCivitaConnection n cov ∧ ∀ X Y : (x : M) → TangentSpace (𝓡 n) x,
        IsSmoothVectorField n X → IsSmoothVectorField n Y →
          ∀ x : M, @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov X Y Y x) (X x) ≤ 0

/-- Two-sided sectional curvature pinching `k₁ ≤ K(σ) ≤ k₂` on all tangent 2-planes. -/
def HasPinchedSectionalCurvature (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    (k₁ k₂ : ℝ) : Prop :=
  ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _),
    IsLeviCivitaConnection n cov ∧ ∀ X Y : (x : M) → TangentSpace (𝓡 n) x,
        IsSmoothVectorField n X → IsSmoothVectorField n Y → ∀ x : M, k₁ * planeAreaSq (X x) (Y x) ≤
              @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov X Y Y x) (X x) ∧
            @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov X Y Y x) (X x) ≤
              k₂ * planeAreaSq (X x) (Y x)

/-- Cartan-Hadamard `n`-manifold: complete, connected, simply connected, and `K ≤ 0`. -/
def IsCartanHadamardManifold (n : ℕ) (M : Type*) [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    [IsRiemannianManifold (𝓡 n) M] : Prop :=
  CompleteSpace M ∧ ConnectedSpace M ∧ SimplyConnectedSpace M ∧ HasNonposSectionalCurvature n M

/-- Canonical Riemannian volume measure predicate on a smooth Riemannian `n`-manifold. -/
def IsRiemannianVolume (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s : Set M, MeasurableSet s → s ⊆ e.source →
    μ s = ∫⁻ y in e '' s, ofReal (sqrt ((Matrix.of fun i j : Fin n =>
        @inner ℝ (TangentSpace (𝓡 n) (e.symm y)) _ (mfderiv (𝓡 n) (𝓡 n) e.symm y (single i 1))
          (mfderiv (𝓡 n) (𝓡 n) e.symm y (single j 1))).det))

/-- Properly discontinuous (discrete) subgroup `Γ ≤ (M ≃ᵢ M)`. -/
def IsDiscreteIsometrySubgroup {M : Type*} [MetricSpace M] (Γ : Subgroup (M ≃ᵢ M)) : Prop :=
  ∀ ⦃K L : Set M⦄, IsCompact K → IsCompact L → {γ : Γ | (⇑γ.1 '' K ∩ L).Nonempty}.Finite

/-- The orbital counting function `N_Γ(x, ρ) = #{γ ∈ Γ : dist x (γ x) ≤ ρ}`. -/
noncomputable def orbitalCount {M : Type*} [MetricSpace M]
    (Γ : Subgroup (M ≃ᵢ M)) (x : M) (ρ : ℝ) : ℕ :=
  Set.ncard {γ : Γ | dist x (γ.1 x) ≤ ρ}

/-- The Riemannian volume `V(x, ρ) = Vol(B(x, ρ))` of the open metric ball of radius `ρ` centered
at `x`. -/
noncomputable def ballVolume {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (x : M) (ρ : ℝ) : ℝ :=
  (μ (Metric.ball x ρ)).toReal

/-- The normalized orbital counting ratio `N_Γ(x, ρ) / V(x, ρ)`. -/
noncomputable def orbitalVolumeRatio {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (Γ : Subgroup (M ≃ᵢ M)) (x : M) (ρ : ℝ) : ℝ :=
  (orbitalCount Γ x ρ : ℝ) / ballVolume μ x ρ

/-- Eventual quasi-decreasing property of `N_Γ(x, ρ) / V(x, ρ)` (MathOverflow #291593). -/
def IsOrbitalVolumeQuasiDecreasing {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (Γ : Subgroup (M ≃ᵢ M)) (x : M) : Prop :=
  ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₀ ≤ ρ₁ → ρ₁ ≤ ρ₂ →
      orbitalVolumeRatio μ Γ x ρ₂ ≤ C * orbitalVolumeRatio μ Γ x ρ₁

/-- Asymptotic equivalence of `F : ℝ → ℝ` to an eventually positive nonincreasing profile. -/
def IsAsymptoticallyDecreasing (F : ℝ → ℝ) : Prop :=
  ∃ G : ℝ → ℝ, Antitone G ∧ (∀ᶠ ρ in atTop, 0 < G ρ) ∧ Tendsto (fun ρ => F ρ / G ρ) atTop (nhds 1)

/-! #### Foundational lemmas on curvature pinching, discreteness, and asymptotic monotonicity -/
/-- On a proper metric space, `Γ ≤ (M ≃ᵢ M)` is discrete iff all orbital balls are finite. -/
theorem isDiscreteIsometrySubgroup_iff_orbital_finite {M : Type*} [MetricSpace M] [ProperSpace M]
    (Γ : Subgroup (M ≃ᵢ M)) :
    IsDiscreteIsometrySubgroup Γ ↔ ∀ (x : M) (ρ : ℝ), {γ : Γ | dist x (γ.1 x) ≤ ρ}.Finite := by
  refine ⟨fun hΓ x ρ => ?_, fun horb K L hK hL => ?_⟩
  · refine (hΓ (isCompact_singleton (x := x)) (isCompact_closedBall x ρ)).subset ?_
    intro γ hγ
    refine ⟨γ.1 x, Set.mem_image_of_mem _ rfl, ?_⟩
    rw [mem_closedBall, dist_comm]; exact hγ
  · rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · refine Set.Finite.subset Set.finite_empty ?_
      intro γ ⟨y, hy, _⟩; simp only [Set.image_empty, Set.mem_empty_iff_false] at hy
    · obtain ⟨rK, hrK⟩ := hK.isBounded.subset_closedBall x
      obtain ⟨rL, hrL⟩ := hL.isBounded.subset_closedBall x
      refine (horb x (rK + rL)).subset ?_
      rintro γ ⟨_, ⟨y, hyK, rfl⟩, hyL⟩
      have h1 : dist y x ≤ rK := mem_closedBall.mp (hrK hyK)
      have h2 : dist (γ.1 y) x ≤ rL := mem_closedBall.mp (hrL hyL)
      change dist x (γ.1 x) ≤ rK + rL
      calc dist x (γ.1 x)
          ≤ dist x (γ.1 y) + dist (γ.1 y) (γ.1 x) := dist_triangle _ _ _
        _ = dist (γ.1 y) x + dist y x := by rw [dist_comm x (γ.1 y), γ.1.dist_eq]
        _ ≤ rK + rL := by linarith
/-- Asymptotic decrease of `N_Γ(x, ρ) / V(x, ρ)` implies `IsOrbitalVolumeQuasiDecreasing`. -/
theorem isOrbitalVolumeQuasiDecreasing_of_isAsymptoticallyDecreasing {M : Type*} [MetricSpace M]
    [MeasurableSpace M] {μ : Measure M} {Γ : Subgroup (M ≃ᵢ M)} {x : M}
    (h : IsAsymptoticallyDecreasing (orbitalVolumeRatio μ Γ x)) :
    IsOrbitalVolumeQuasiDecreasing μ Γ x := by
  rcases h with ⟨G, hG_anti, hG_pos, hlim⟩
  have hband : ∀ᶠ ρ in atTop, (1 / 2 : ℝ) < orbitalVolumeRatio μ Γ x ρ / G ρ ∧
        orbitalVolumeRatio μ Γ x ρ / G ρ < (3 / 2 : ℝ) :=
    hlim.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  rcases (eventually_atTop.mp (hG_pos.and hband)) with ⟨R, hR⟩
  refine ⟨max R 1, by positivity, 3, by norm_num, fun ρ₁ ρ₂ _ hρ₁ hρ₂ => ?_⟩
  have h1R : R ≤ ρ₁ := (le_max_left R 1).trans hρ₁
  have h2R : R ≤ ρ₂ := h1R.trans hρ₂
  obtain ⟨hG1, h1_lo, _⟩ := hR ρ₁ h1R
  obtain ⟨hG2, _, h2_hi⟩ := hR ρ₂ h2R
  have hlo : (1 / 2 : ℝ) * G ρ₁ < orbitalVolumeRatio μ Γ x ρ₁ := (lt_div_iff₀ hG1).mp h1_lo
  have hhi : orbitalVolumeRatio μ Γ x ρ₂ < (3 / 2 : ℝ) * G ρ₂ := (div_lt_iff₀ hG2).mp h2_hi
  have hmono : G ρ₂ ≤ G ρ₁ := hG_anti hρ₂
  linarith
lemma not_qd_jmp {M : Type*} [MetricSpace M]
    [MeasurableSpace M] {μ : Measure M} {Γ : Subgroup (M ≃ᵢ M)} {x : M}
    (hjump : ∀ R C : ℝ, 0 ≤ R → 0 < C → ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₁ ∧ R ≤ ρ₁ ∧ ρ₁ ≤ ρ₂ ∧
        C * orbitalVolumeRatio μ Γ x ρ₁ < orbitalVolumeRatio μ Γ x ρ₂) :
    ¬ IsOrbitalVolumeQuasiDecreasing μ Γ x := by
  rintro ⟨ρ₀, hρ₀, C, hC, hle⟩
  obtain ⟨ρ₁, ρ₂, hpos, h1, h12, hgt⟩ := hjump ρ₀ C hρ₀ hC
  exact not_le_of_gt hgt (hle ρ₁ ρ₂ hpos h1 h12)

/-! ### Section 2: Universal positive theorems — homogeneous spaces, cocompact groups, and `ℝ^n` -/

/-! #### Flat Euclidean space `ℝ^n`: Cartan-Hadamard structure and universal `5^n` monotonicity -/
/-! ### Section 3: Multi-warped Cartan-Hadamard `n`-manifolds `WarpedSpace` (`n = m + 1 ≥ 2`) -/

/-- Smooth warping profiles `w : Fin m → ℝ → ℝ` with `w_i(0) = 0`. -/
structure WarpingData (m : ℕ) where
  /-- The logarithmic horospherical warping profile `w_i : ℝ → ℝ` of the `i`-th fiber factor. -/
  w : Fin m → ℝ → ℝ
  /-- Each warping profile `w_i` is `C^∞` smooth on `ℝ`. -/
  smooth : ∀ i : Fin m, ContDiff ℝ ∞ (w i)
lemma wKer_cont {m : ℕ} (W : WarpingData m) (ρ u₀ : ℝ) :
    Continuous (fun u : ℝ => exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u))) :=
  continuous_exp.comp (continuous_finsetSum _ fun i _ => ((W.smooth i).continuous.comp
    (((continuous_const.add continuous_const).add continuous_id).div_const 2)).sub
    (W.smooth i).continuous)
/-- The `(m + 1)`-dimensional multi-warped smooth manifold `ℝ × ℝ^m` for `W : WarpingData m`. -/
structure WarpedSpace {m : ℕ} (_W : WarpingData m) where
  /-- The underlying coordinate vector in `ℝ^{m + 1}`. -/
  coords : EuclideanSpace ℝ (Fin (m + 1))

section WarpedManifold

variable {m : ℕ} (W : WarpingData m)

/-- Global topology on `WarpedSpace W` induced from `EuclideanSpace ℝ (Fin (m + 1))`. -/
instance instTopologicalSpaceWarpedSpace : TopologicalSpace (WarpedSpace W) :=
  TopologicalSpace.induced WarpedSpace.coords inferInstance

/-- The canonical global coordinate homeomorphism `WarpedSpace W ≃ₜ EuclideanSpace ℝ (Fin (m +
1))`. -/
def wChart : WarpedSpace W ≃ₜ EuclideanSpace ℝ (Fin (m + 1)) where
  toFun := WarpedSpace.coords
  invFun := WarpedSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id
instance instChartedSpaceWarpedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) (WarpedSpace W) where
  atlas := {(wChart W).toOpenPartialHomeomorph}
  chartAt _ := (wChart W).toOpenPartialHomeomorph
  mem_chart_source _ := trivial
  chart_mem_atlas _ := rfl
instance instIsManifoldWarpedSpace : IsManifold (𝓡 (m + 1)) ∞ (WarpedSpace W) where
  compatible := by
    intro e e' he he'
    have h1 : e = (wChart W).toOpenPartialHomeomorph := he
    have h2 : e' = (wChart W).toOpenPartialHomeomorph := he'
    subst h1 h2
    have htrans : (wChart W).toOpenPartialHomeomorph.symm.trans
        (wChart W).toOpenPartialHomeomorph =
        OpenPartialHomeomorph.refl (Euc (m + 1)) := by
      ext y <;> simp
    rw [htrans]; exact (contDiffGroupoid ∞ (𝓡 (m + 1))).id_mem
instance instT3SpaceWarpedSpace : T3Space (WarpedSpace W) := (wChart W).isEmbedding.t3Space
instance instSecondCountableWarpedSpace : SecondCountableTopology (WarpedSpace W) :=
  (wChart W).secondCountableTopology
instance instConnectedSpaceWarpedSpace : ConnectedSpace (WarpedSpace W) :=
  (wChart W).symm.surjective.connectedSpace (wChart W).symm.continuous
instance instSimplyConnectedSpaceWarpedSpace : SimplyConnectedSpace (WarpedSpace W) :=
  ContinuousMap.HomotopyEquiv.simplyConnectedSpace
    (hY := @SimplyConnectedSpace.ofContractible (EuclideanSpace ℝ (Fin (m + 1))) _
      RealTopologicalVectorSpace.contractibleSpace)
    (wChart W).toHomotopyEquiv
instance instMeasurableSpaceWarpedSpace : MeasurableSpace (WarpedSpace W) := borel (WarpedSpace W)
instance instBorelSpaceWarpedSpace : BorelSpace (WarpedSpace W) := ⟨rfl⟩

/-- Coordinate projection `k : Fin (m + 1)` as a continuous linear functional on `ℝ^{m + 1}`. -/
noncomputable def pCLM (n : ℕ) (k : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

@[simp]
lemma pCLM_ap {n : ℕ} (k : Fin n) (v : EuclideanSpace ℝ (Fin n)) : pCLM n k v = v.ofLp k := rfl

/-- Rank-one symmetric bilinear form `(ξ, η) ↦ ξ_k * η_k` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordBilinCLM (n : ℕ) (k : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℝ (pCLM n k)).comp (pCLM n k)

@[simp]
lemma coordBilinCLM_apply {n : ℕ} (k : Fin n) (v w : EuclideanSpace ℝ (Fin n)) :
    coordBilinCLM n k v w = v.ofLp k * w.ofLp k := by
  simp [coordBilinCLM, mul_comm]

/-- Diagonal warped metric bilinear form `g_u` on `ℝ^{m + 1}` at radial coordinate `u`. -/
noncomputable def wInn (u : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  coordBilinCLM (m + 1) 0 + ∑ i : Fin m, exp (-2 * W.w i u) • coordBilinCLM (m + 1) i.succ
lemma wInn_ap (u : ℝ) (ξ η : EuclideanSpace ℝ (Fin (m + 1))) : wInn W u ξ η = ξ.ofLp 0 * η.ofLp 0 +
        ∑ i : Fin m, exp (-2 * W.w i u) * (ξ.ofLp i.succ * η.ofLp i.succ) := by
  simp [wInn]

/-- Rank-one scaling `r ↦ r • coordBilinCLM n k` as a continuous linear map. -/
noncomputable def scaleCoordBilinCLM (n : ℕ) (k : Fin n) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (coordBilinCLM n k)
lemma cDiff_wInn : ContDiff ℝ ∞ (wInn W) := by
  let _ : NormedAddCommGroup (Euc (m + 1) →L[ℝ] Euc (m + 1) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (Euc (m + 1) →L[ℝ] Euc (m + 1) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  have heq : wInn W = fun u : ℝ => coordBilinCLM (m + 1) 0 +
        ∑ i : Fin m, scaleCoordBilinCLM (m + 1) i.succ (exp (-2 * W.w i u)) := rfl
  rw [heq]
  have hsum : ∀ s : Finset (Fin m), ContDiff ℝ ∞ (fun u : ℝ =>
      ∑ i ∈ s, scaleCoordBilinCLM (m + 1) i.succ (exp (-2 * W.w i u))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]; exact contDiff_const
    | insert i s his ih =>
      have hi : ContDiff ℝ ∞ (fun u : ℝ =>
          scaleCoordBilinCLM (m + 1) i.succ (exp (-2 * W.w i u))) :=
        (scaleCoordBilinCLM (m + 1) i.succ).contDiff.comp
          (Real.contDiff_exp.comp ((contDiff_const (c := (-2 : ℝ))).mul (W.smooth i)))
      have hfeq : (fun u : ℝ =>
          ∑ j ∈ insert i s, scaleCoordBilinCLM (m + 1) j.succ (exp (-2 * W.w j u))) =
          fun u : ℝ => scaleCoordBilinCLM (m + 1) i.succ (exp (-2 * W.w i u)) +
            ∑ j ∈ s, scaleCoordBilinCLM (m + 1) j.succ (exp (-2 * W.w j u)) :=
        funext fun _ => sum_insert his
      rw [hfeq]; exact hi.add ih
  exact contDiff_const.add (hsum Finset.univ)
lemma wTriv_snd (p q : WarpedSpace W) (v : TangentSpace (𝓡 (m + 1)) q) :
    (trivializationAt (EuclideanSpace ℝ (Fin (m + 1))) (TangentSpace (𝓡 (m + 1))) p
      ⟨q, v⟩).2 = (v : Euc (m + 1)) := by
  have h := congrArg Prod.snd (TangentBundle.trivializationAt_apply (I := 𝓡 (m + 1)) p ⟨q, v⟩)
  dsimp only at h
  have hwr : (((chartAt (EuclideanSpace ℝ (Fin (m + 1))) p).extend (𝓡 (m + 1))) ∘
      ((chartAt (EuclideanSpace ℝ (Fin (m + 1))) q).extend (𝓡 (m + 1))).symm) = id := rfl
  have hrg : Set.range (𝓡 (m + 1)) = Set.univ := by simp
  rw [h, hwr, hrg, fderivWithin_univ, fderiv_id]
  rfl
lemma wMet_sym (p : WarpedSpace W) (ξ η : TangentSpace (𝓡 (m + 1)) p) :
    wInn W (p.coords.ofLp 0) ξ η = wInn W (p.coords.ofLp 0) η ξ := by
  let a : Euc (m + 1) := ξ
  let b : Euc (m + 1) := η
  change wInn W (p.coords.ofLp 0) a b = wInn W (p.coords.ofLp 0) b a
  rw [wInn_ap, wInn_ap]; simp only [mul_comm]
lemma wMet_pos (p : WarpedSpace W) (ξ : TangentSpace (𝓡 (m + 1)) p) (hξ : ξ ≠ 0) :
    0 < wInn W (p.coords.ofLp 0) ξ ξ := by
  let a : Euc (m + 1) := ξ
  change 0 < wInn W (p.coords.ofLp 0) a a; rw [wInn_ap]
  have hS : ∀ i : Fin m, 0 ≤ exp (-2 * W.w i (p.coords.ofLp 0)) *
      (a.ofLp i.succ * a.ofLp i.succ) := fun _ => mul_nonneg (exp_pos _).le (mul_self_nonneg _)
  have hne : ∃ k : Fin (m + 1), a.ofLp k ≠ 0 := by
    by_contra h; apply hξ; change a = 0; ext k; exact Classical.not_not.mp fun hk => h ⟨k, hk⟩
  rcases hne with ⟨k, hk⟩
  exact Fin.cases (fun h => add_pos_of_pos_of_nonneg (mul_self_pos.mpr h)
      (sum_nonneg fun j _ => hS j))
    (fun i hi => add_pos_of_nonneg_of_pos (mul_self_nonneg _) (Finset.sum_pos' (fun j _ => hS j)
      ⟨i, Finset.mem_univ i, mul_pos (exp_pos _) (mul_self_pos.mpr hi)⟩)) k hk
lemma wMet_vN (p : WarpedSpace W) : Bornology.IsVonNBounded ℝ
    {ξ : TangentSpace (𝓡 (m + 1)) p | wInn W (p.coords.ofLp 0) ξ ξ < 1} := by
  let u : ℝ := p.coords.ofLp 0
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (Fin.cases (1 : ℝ) fun i : Fin m => exp (-2 * W.w i u))
  have hcp : 0 < c := (Finset.lt_inf'_iff _).mpr fun k _ =>
    Fin.cases zero_lt_one (fun i => exp_pos (-2 * W.w i u)) k
  have hcl : ∀ k : Fin (m + 1), c ≤ Fin.cases (1 : ℝ) (fun i : Fin m => exp (-2 * W.w i u)) k :=
    fun k => inf'_le _ (Finset.mem_univ k)
  refine (NormedSpace.isVonNBounded_ball ℝ (Euc (m + 1)) (sqrt (1 / c))).subset fun ξ hξ => ?_
  let a : Euc (m + 1) := ξ
  have hlt : wInn W u a a < 1 := hξ
  have hns : c * ‖a‖ ^ 2 ≤ wInn W u a a := by
    rw [EuclideanSpace.norm_eq, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_succ, mul_add, mul_sum, wInn_ap]
    have h0 : c * ‖a.ofLp 0‖ ^ 2 ≤ 1 * (a.ofLp 0 * a.ofLp 0) := by
      rw [norm_eq_abs, sq_abs, sq]; exact mul_le_r (hcl 0) (mul_self_nonneg _)
    have hs : ∑ i : Fin m, c * ‖a.ofLp i.succ‖ ^ 2 ≤
        ∑ i : Fin m, exp (-2 * W.w i u) * (a.ofLp i.succ * a.ofLp i.succ) :=
      sum_le_sum fun i _ => by
        rw [norm_eq_abs, sq_abs, sq]; exact mul_le_r (hcl i.succ) (mul_self_nonneg _)
    linarith
  change a ∈ Metric.ball (0 : Euc (m + 1)) (sqrt (1 / c)); rw [mem_ball, dist_zero_right]
  exact lt_sqrt_of_sq_lt ((lt_div_iff₀ hcp).mpr (by rw [mul_comm]; linarith))
lemma wMet_sm : ContMDiff (𝓡 (m + 1)) ((𝓡 (m + 1)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)) ∞
      (fun p : WarpedSpace W => TotalSpace.mk'
        (E := fun r : WarpedSpace W =>
          TangentSpace (𝓡 (m + 1)) r →L[ℝ] TangentSpace (𝓡 (m + 1)) r →L[ℝ] ℝ)
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) p
        (wInn W (p.coords.ofLp 0))) := fun p => by
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have hco : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ (fun q : WarpedSpace W => q.coords) :=
    contMDiff_iff.mpr ⟨continuous_induced_dom, fun _ _ => contDiffOn_id⟩
  refine (((cDiff_wInn W).comp (pCLM (m + 1) 0).contDiff).contDiffAt.contMDiffAt.comp p
    hco.contMDiffAt).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  ext ξ η
  let tr := trivializationAt (EuclideanSpace ℝ (Fin (m + 1))) (TangentSpace (𝓡 (m + 1))) p
  have hmem : q ∈ tr.baseSet := mem_univ q
  have hsymm : ∀ v : EuclideanSpace ℝ (Fin (m + 1)),
      tr.symmL ℝ q v = (v : TangentSpace (𝓡 (m + 1)) q) := fun v =>
    (tr.linearEquivAt ℝ q hmem).injective (by
      have h := tr.continuousLinearMapAt_symmL (R := ℝ) hmem v
      rw [Trivialization.continuousLinearMapAt_apply, tr.coe_linearMapAt_of_mem hmem] at h
      exact h.trans (wTriv_snd W p q v).symm)
  have h1s := congrArg (fun z => z.2 ξ η) (hom_trivializationAt_apply (σ := RingHom.id ℝ)
    (F₁ := EuclideanSpace ℝ (Fin (m + 1)))
    (E₁ := (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _))
    (F₂ := EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (E₂ := fun r : WarpedSpace W => TangentSpace (𝓡 (m + 1)) r →L[ℝ] ℝ)
    p ⟨q, wInn W (q.coords.ofLp 0)⟩)
  have h2 : ∀ α : TangentSpace (𝓡 (m + 1)) q →L[ℝ] ℝ,
      (trivializationAt (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
        (fun r : WarpedSpace W => TangentSpace (𝓡 (m + 1)) r →L[ℝ] ℝ) p ⟨q, α⟩).2 η =
        α (tr.symmL ℝ q η) := fun α => by
    have hhs := congrArg (fun z => z.2 η) (hom_trivializationAt_apply (σ := RingHom.id ℝ)
      (F₁ := EuclideanSpace ℝ (Fin (m + 1)))
      (E₁ := (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _))
      (F₂ := ℝ) (E₂ := fun _ : WarpedSpace W => ℝ) p ⟨q, α⟩)
    dsimp only [inCoordinates, ContinuousLinearMap.comp_apply] at hhs
    rw [hhs, Trivialization.continuousLinearMapAt_apply,
      (trivializationAt ℝ (fun _ : WarpedSpace W => ℝ) p).coe_linearMapAt_of_mem
        (show q ∈ (trivializationAt ℝ (fun _ : WarpedSpace W => ℝ) p).baseSet from mem_univ q)]
    rfl
  dsimp only [inCoordinates, ContinuousLinearMap.comp_apply] at h1s
  rw [h1s, Trivialization.continuousLinearMapAt_apply,
    (trivializationAt (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
      (fun r : WarpedSpace W => TangentSpace (𝓡 (m + 1)) r →L[ℝ] ℝ) p).coe_linearMapAt_of_mem
      (by simp [mem_univ])]
  refine (h2 _).trans ?_
  change wInn W (q.coords.ofLp 0) (tr.symmL ℝ q ξ) (tr.symmL ℝ q η) =
    wInn W (q.coords.ofLp 0) ξ η
  rw [hsymm ξ, hsymm η]
/-- Smooth Riemannian metric tensor on `WarpedSpace W`. -/
noncomputable def warpedRiemannianMetric :
    ContMDiffRiemannianMetric (𝓡 (m + 1)) ∞ (EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) where
  inner p := wInn W (p.coords.ofLp 0)
  symm := wMet_sym W
  pos := wMet_pos W
  isVonNBounded := wMet_vN W
  contMDiff := wMet_sm W
noncomputable instance instRiemannianBundleWarpedSpace :
    RiemannianBundle (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) :=
  ⟨(warpedRiemannianMetric W).toRiemannianMetric⟩
instance instIsContMDiffRiemannianBundleWarpedSpace :
    IsContMDiffRiemannianBundle (𝓡 (m + 1)) ∞ (EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) :=
  ⟨(warpedRiemannianMetric W).inner, (warpedRiemannianMetric W).contMDiff, fun _ _ _ => rfl⟩
instance instIsContinuousRiemannianBundleWarpedSpace :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) :=
  ⟨(warpedRiemannianMetric W).inner, (warpedRiemannianMetric W).contMDiff.continuous,
    fun _ _ _ => rfl⟩
lemma wInner (p : WarpedSpace W) (ξ η : TangentSpace (𝓡 (m + 1)) p) :
    @inner ℝ (TangentSpace (𝓡 (m + 1)) p) _ ξ η = (ξ : EuclideanSpace ℝ (Fin (m + 1))).ofLp 0 *
          (η : EuclideanSpace ℝ (Fin (m + 1))).ofLp 0 +
        ∑ i : Fin m, exp (-2 * W.w i (p.coords.ofLp 0)) *
          ((ξ : EuclideanSpace ℝ (Fin (m + 1))).ofLp i.succ *
            (η : EuclideanSpace ℝ (Fin (m + 1))).ofLp i.succ) :=
  wInn_ap W (p.coords.ofLp 0)
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) (η : EuclideanSpace ℝ (Fin (m + 1)))
lemma wNorm (p : WarpedSpace W) (ξ : TangentSpace (𝓡 (m + 1)) p) : ‖ξ‖ = sqrt
      ((ξ : EuclideanSpace ℝ (Fin (m + 1))).ofLp 0 ^ 2 +
        ∑ i : Fin m, exp (-2 * W.w i (p.coords.ofLp 0)) *
          (ξ : EuclideanSpace ℝ (Fin (m + 1))).ofLp i.succ ^ 2) := by
  rw [norm_eq_sqrt_real_inner, wInner]; simp only [sq]
lemma wSm_coords : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ (fun q : WarpedSpace W => q.coords) :=
  contMDiff_iff.mpr ⟨continuous_induced_dom, fun _ _ => contDiffOn_id⟩
lemma wSm_mk : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞
      (fun y : Euc (m + 1) => (⟨y⟩ : WarpedSpace W)) :=
  contMDiff_iff.mpr ⟨(wChart W).symm.continuous, fun _ _ => contDiffOn_id⟩
lemma warped_mfderiv_mk_apply (y v : Euc (m + 1)) : (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
      (fun z : Euc (m + 1) => (⟨z⟩ : WarpedSpace W)) y v :
      Euc (m + 1)) = v := by
  let mkW : Euc (m + 1) → WarpedSpace W := fun z => ⟨z⟩
  have hmd : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) mkW y :=
    (wSm_mk W).contMDiffAt.mdifferentiableAt (by simp)
  have hdef : (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) mkW y v : Euc (m + 1)) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) y mkW)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) y y) v := by
    classical
    have hif : (if MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) mkW y then
        fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) y mkW)
          (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) y y) else 0) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) y mkW)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) y y) := if_pos hmd
    exact congrArg (fun L => L v) hif
  have hwr : writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) y mkW = id := rfl
  have hrg : Set.range (𝓡 (m + 1)) = Set.univ := by simp
  rw [hdef, hwr, hrg, fderivWithin_univ, fderiv_id]
  rfl
lemma warped_mfderiv_coords_apply (p : WarpedSpace W) (ξ : TangentSpace (𝓡 (m + 1)) p) :
    (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (fun q : WarpedSpace W => q.coords) p ξ :
      Euc (m + 1)) = (ξ : Euc (m + 1)) := by
  let coW : WarpedSpace W → Euc (m + 1) := fun q => q.coords
  have hmd : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) coW p :=
    (wSm_coords W).contMDiffAt.mdifferentiableAt (by simp)
  have hdef : (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) coW p ξ : Euc (m + 1)) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) p coW)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p)
        (ξ : Euc (m + 1)) := by
    classical
    have hif : (if MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) coW p then
        fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) p coW)
          (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p) else 0) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) p coW)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p) := if_pos hmd
    exact congrArg (fun L => L (ξ : Euc (m + 1))) hif
  have hwr : writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) p coW = id := rfl
  have hrg : Set.range (𝓡 (m + 1)) = Set.univ := by simp
  rw [hdef, hwr, hrg, fderivWithin_univ, fderiv_id]
  rfl
lemma wMfd_real {g : WarpedSpace W → ℝ} {p : WarpedSpace W}
    (hgc : DifferentiableAt ℝ (fun y : Euc (m + 1) => g ⟨y⟩) p.coords)
    (ξ : TangentSpace (𝓡 (m + 1)) p) :
    (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p ξ : ℝ) = fderiv ℝ (fun y : Euc (m + 1) => g ⟨y⟩) p.coords
        (ξ : Euc (m + 1)) := by
  let gc : Euc (m + 1) → ℝ := fun y => g ⟨y⟩
  have hmd : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p :=
    (mdifferentiableAt_iff_differentiableAt.mpr hgc).comp p
      ((wSm_coords W).contMDiffAt.mdifferentiableAt (by simp))
  have hdef : (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p ξ : ℝ) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) p g)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p)
        (ξ : Euc (m + 1)) := by
    classical
    have hif : (if MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p then
        fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) p g)
          (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p) else 0) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) p g)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p) := if_pos hmd
    exact congrArg (fun L => L (ξ : Euc (m + 1))) hif
  have hwr : writtenInExtChartAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) p g = gc := rfl
  have hrg : Set.range (𝓡 (m + 1)) = Set.univ := by simp
  have hex : extChartAt (𝓡 (m + 1)) p p = p.coords := rfl
  rw [hdef, hwr, hrg, fderivWithin_univ, hex]
lemma wMfd_one {c : ℝ → Euc (m + 1)} {t : ℝ} (hc : DifferentiableAt ℝ c t) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun s => (⟨c s⟩ : WarpedSpace W)) t 1 :
      Euc (m + 1)) = deriv c t := by
  let mkW : Euc (m + 1) → WarpedSpace W := fun y => ⟨y⟩
  have h1 : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) mkW (c t) :=
    (wSm_mk W).contMDiffAt.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (m + 1)) c t :=
    mdifferentiableAt_iff_differentiableAt.mpr hc
  have hcomp := mfderiv_comp t h1 h2
  change ((mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (mkW ∘ c) t) 1 : Euc (m + 1)) = deriv c t
  rw [hcomp, ContinuousLinearMap.comp_apply]
  have hmc : (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) c t 1 : EuclideanSpace ℝ (Fin (m + 1))) = deriv c t := by
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) c t) (1 : ℝ) = fderiv ℝ c t (1 : ℝ); rw [mfderiv_eq_fderiv]
    rfl
  exact (warped_mfderiv_mk_apply W (c t) _).trans hmc
lemma warped_riemannianEDist_ne_top (p q : WarpedSpace W) :
    riemannianEDist (𝓡 (m + 1)) p q ≠ ⊤ := by
  let c : ℝ → Euc (m + 1) := fun t => AffineMap.lineMap p.coords q.coords t
  let γ : ℝ → WarpedSpace W := fun t => ⟨c t⟩
  have hc_smooth : ContDiff ℝ ∞ c :=
    (ContinuousAffineMap.lineMap (R := ℝ) p.coords q.coords).contDiff
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 γ (Icc 0 1) :=
    ((wSm_mk W).comp hc_smooth.contMDiff).contMDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
  have hle : riemannianEDist (𝓡 (m + 1)) p q ≤ pathELength (𝓡 (m + 1)) γ 0 1 :=
    riemannianEDist_le_pathELength hγ_smooth (by simp [γ, c]) (by simp [γ, c]) zero_le_one
  refine ne_top_of_le_ne_top ?_ hle
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  let spd : ℝ → ℝ := fun t => ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1‖
  have hspd_cont : Continuous spd := by
    have hfun : spd = fun t => sqrt ((deriv c t).ofLp 0 ^ 2 +
          ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) * (deriv c t).ofLp i.succ ^ 2) := by
      ext t; dsimp only [spd]
      rw [wNorm, wMfd_one W (hc_smooth.differentiable (by simp) t)]
    rw [hfun]
    have hc1 : ContDiff ℝ 1 c := hc_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
    have hdc : Continuous (deriv c) := hc1.continuous_deriv le_rfl
    have hc0 : Continuous (fun t => (c t).ofLp 0) :=
      (pCLM (m + 1) 0).continuous.comp hc_smooth.continuous
    refine continuous_sqrt.comp (Continuous.add ?_ (continuous_finsetSum _ fun i _ => ?_))
    · exact ((pCLM (m + 1) 0).continuous.comp hdc).pow 2
    · refine Continuous.mul ?_ (((pCLM (m + 1) i.succ).continuous.comp hdc).pow 2)
      exact continuous_exp.comp (continuous_const.mul ((W.smooth i).continuous.comp hc0))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hspd_cont.continuousOn
  have hbd : ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1‖ₑ ≤
      ∫⁻ _t in Icc (0 : ℝ) 1, ofReal (max B 0) := by
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    rw [← ofReal_norm]
    refine ofReal_le_ofReal ?_
    have htB : ‖spd t‖ ≤ B := hB t ht
    rw [norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at htB; exact htB.trans (le_max_left B 0)
  refine ne_top_of_le_ne_top ?_ hbd
  simp

/-- Canonical Riemannian path-length `MetricSpace` instance on `WarpedSpace W`. -/
noncomputable instance instMetricSpaceWarpedSpace : MetricSpace (WarpedSpace W) :=
  (EMetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (WarpedSpace W)).toMetricSpace
    (warped_riemannianEDist_ne_top W)
instance instIsRiemannianManifoldWarpedSpace : IsRiemannianManifold (𝓡 (m + 1)) (WarpedSpace W) :=
  ⟨fun _ _ => rfl⟩
lemma wDist_int {p q : WarpedSpace W}
    {c : ℝ → EuclideanSpace ℝ (Fin (m + 1))} {a b : ℝ} (hab : a ≤ b)
    (hc : ContDiff ℝ 1 c) (ha : c a = p.coords) (hb : c b = q.coords) :
    dist p q ≤ ∫ t in Icc a b, sqrt ((deriv c t).ofLp 0 ^ 2 +
        ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) * (deriv c t).ofLp i.succ ^ 2) := by
  let γ : ℝ → WarpedSpace W := fun t => ⟨c t⟩
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 γ (Icc a b) :=
    (((wSm_mk W).of_le (WithTop.coe_le_coe.mpr le_top)).comp hc.contMDiff).contMDiffOn
  have hed : edist p q ≤ pathELength (𝓡 (m + 1)) γ a b :=
    riemannianEDist_le_pathELength hγ (congrArg WarpedSpace.mk ha) (congrArg WarpedSpace.mk hb) hab
  let f : ℝ → ℝ := fun t => sqrt ((deriv c t).ofLp 0 ^ 2 +
      ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) * (deriv c t).ofLp i.succ ^ 2)
  have hf_nn : ∀ t, 0 ≤ f t := fun _ => sqrt_nonneg _
  have hf_cont : Continuous f := by
    have hdc : Continuous (deriv c) := hc.continuous_deriv le_rfl
    have hc0 : Continuous (fun t => (c t).ofLp 0) := (pCLM (m + 1) 0).continuous.comp hc.continuous
    refine continuous_sqrt.comp (Continuous.add ?_ (continuous_finsetSum _ fun i _ => ?_))
    · exact ((pCLM (m + 1) 0).continuous.comp hdc).pow 2
    · refine Continuous.mul ?_ (((pCLM (m + 1) i.succ).continuous.comp hdc).pow 2)
      exact continuous_exp.comp (continuous_const.mul ((W.smooth i).continuous.comp hc0))
  have hpath : pathELength (𝓡 (m + 1)) γ a b = ofReal (∫ t in Icc a b, f t) := by
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    have hlint : ∫⁻ t in Icc a b, ofReal (f t) = ofReal (∫ t in Icc a b, f t) :=
      (ofReal_integral_eq_lintegral_ofReal
        (hf_cont.continuousOn.integrableOn_compact isCompact_Icc)
        (Eventually.of_forall hf_nn)).symm
    rw [← hlint]
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [← ofReal_norm, wNorm W (γ t)]
    have hv := wMfd_one W (hc.differentiable one_ne_zero t)
    exact congrArg (fun r => ofReal (sqrt r))
      (congrArg₂ (· + ·) (congrArg (fun z => z.ofLp 0 ^ 2) hv) (sum_congr rfl fun i _ =>
          congrArg (fun z => exp (-2 * W.w i ((c t).ofLp 0)) * z.ofLp i.succ ^ 2) hv))
  rw [dist_edist]
  calc (edist p q).toReal ≤ (ofReal (∫ t in Icc a b, f t)).toReal :=
        toReal_mono ENNReal.ofReal_ne_top (hed.trans_eq hpath)
    _ = ∫ t in Icc a b, f t :=
        toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun t _ => hf_nn t)
lemma wCurve_lt {p q : WarpedSpace W} {ρ : ℝ} (hρ : dist p q < ρ) : ∃ c : ℝ → Euc (m + 1),
      ContDiffOn ℝ 1 c (Icc 0 1) ∧ c 0 = p.coords ∧ c 1 = q.coords ∧ ∫ t in Icc (0 : ℝ) 1, sqrt
          ((derivWithin c (Icc 0 1) t).ofLp 0 ^ 2 + ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) *
              (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2) < ρ := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt dist_nonneg hρ
  have hed : riemannianEDist (𝓡 (m + 1)) p q < ofReal ρ := by
    change edist p q < ofReal ρ; rwa [edist_lt_ofReal]
  obtain ⟨γ, hγ0, hγ1, hγ_smooth, hlen, _, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hed (zero_lt_one' ℝ)
  let c : ℝ → Euc (m + 1) := fun t => (γ t).coords
  have hc_on : ContDiffOn ℝ 1 c (Icc 0 1) := by
    have hcm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 c (Icc 0 1) :=
      (((wSm_coords W).of_le (WithTop.coe_le_coe.mpr le_top)).comp hγ_smooth).contMDiffOn
    exact contMDiffOn_iff_contDiffOn.mp hcm
  refine ⟨c, hc_on, congrArg WarpedSpace.coords hγ0, congrArg WarpedSpace.coords hγ1, ?_⟩
  let spd : ℝ → ℝ := fun t => sqrt ((derivWithin c (Icc 0 1) t).ofLp 0 ^ 2 +
      ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) * (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2)
  have hspd_nn : ∀ t, 0 ≤ spd t := fun _ => sqrt_nonneg _
  have hspd_cont : ContinuousOn spd (Icc 0 1) := by
    have hdc : ContinuousOn (derivWithin c (Icc 0 1)) (Icc 0 1) :=
      hc_on.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hc0 : ContinuousOn (fun t => (c t).ofLp 0) (Icc 0 1) :=
      (pCLM (m + 1) 0).continuous.comp_continuousOn hc_on.continuousOn
    refine continuous_sqrt.comp_continuousOn
      (ContinuousOn.add ?_ (continuousOn_finsetSum _ fun i _ => ?_))
    · exact ((pCLM (m + 1) 0).continuous.comp_continuousOn hdc).pow 2
    · refine ContinuousOn.mul ?_ (((pCLM (m + 1) i.succ).continuous.comp_continuousOn hdc).pow 2)
      exact continuous_exp.comp_continuousOn
        (continuousOn_const.mul ((W.smooth i).continuous.comp_continuousOn hc0))
  have hspd_int : IntegrableOn spd (Icc 0 1) := hspd_cont.integrableOn_compact isCompact_Icc
  have hpath : pathELength (𝓡 (m + 1)) γ 0 1 = ofReal (∫ t in Icc (0 : ℝ) 1, spd t) := by
    rw [pathELength_eq_lintegral_mfderiv_Ioo, ← restrict_Ioo_eq_restrict_Icc]
    have hlint : ∫⁻ t in Ioo (0 : ℝ) 1, ofReal (spd t) = ofReal (∫ t in Ioo (0 : ℝ) 1, spd t) :=
      (ofReal_integral_eq_lintegral_ofReal (hspd_int.mono_set Ioo_subset_Icc_self)
        (Eventually.of_forall hspd_nn)).symm
    rw [← hlint]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hcd : DifferentiableAt ℝ c t :=
      (hc_on.differentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).differentiableAt hnhds
    have hdw : deriv c t = derivWithin c (Icc 0 1) t := (hcd.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ⟨ht.1.le, ht.2.le⟩)).symm
    have hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1 : EuclideanSpace ℝ (Fin (m + 1))) =
        derivWithin c (Icc 0 1) t := (wMfd_one W hcd).trans hdw
    rw [← ofReal_norm, wNorm W (γ t)]
    exact congrArg (fun r => ofReal (sqrt r))
      (congrArg₂ (· + ·) (congrArg (fun z => z.ofLp 0 ^ 2) hv) (sum_congr rfl fun i _ =>
          congrArg (fun z => exp (-2 * W.w i ((c t).ofLp 0)) * z.ofLp i.succ ^ 2) hv))
  rw [hpath, ofReal_lt_ofReal_iff hρ0] at hlen; exact hlen
private lemma abs_sub_le_setIntegral_derivWithin {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |f b - f a| ≤ ∫ t in Icc a b, |derivWithin f (Icc 0 1) t| := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  have hct : ContinuousOn (derivWithin f (Icc 0 1)) (Icc a b) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).mono hsub
  have hftc : ∫ t in a..b, derivWithin f (Icc 0 1) t = f b - f a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le (hf.continuousOn.mono hsub)
      (fun t ht => ?_) (hct.intervalIntegrable_of_Icc hlt.le)
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds (lt_of_le_of_lt ha ht.1)
      (lt_of_lt_of_le ht.2 hb)
    have hd : DifferentiableAt ℝ f t :=
      (hf.differentiableOn one_ne_zero t (hsub ⟨ht.1.le, ht.2.le⟩)).differentiableAt hnhds
    have heq : derivWithin f (Icc 0 1) t = deriv f t := hd.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t (hsub ⟨ht.1.le, ht.2.le⟩))
    rw [heq]; exact hd.hasDerivAt
  rw [← hftc, intervalIntegral.integral_of_le hlt.le, ← restrict_Ioc_eq_restrict_Icc]
  simpa only [norm_eq_abs] using norm_integral_le_integral_norm (f := derivWithin f (Icc 0 1))
lemma wCoord0_le (p q : WarpedSpace W) :
    |q.coords.ofLp 0 - p.coords.ofLp 0| ≤ dist p q := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc, hc0, hc1, hlen⟩ := wCurve_lt W (lt_add_of_pos_right _ hε)
  let u : ℝ → ℝ := fun t => (c t).ofLp 0
  have hu : ContDiffOn ℝ 1 u (Icc 0 1) := (pCLM (m + 1) 0).contDiff.comp_contDiffOn hc
  have hdu : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) t =
      (derivWithin c (Icc 0 1) t).ofLp 0 := by
    intro t ht
    have hd := (hc.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    exact (((pCLM (m + 1) 0).hasFDerivAt.comp_hasDerivWithinAt t hd).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht))
  have hftc : |u 1 - u 0| ≤ ∫ t in Icc (0 : ℝ) 1, |derivWithin u (Icc 0 1) t| :=
    abs_sub_le_setIntegral_derivWithin hu le_rfl zero_le_one le_rfl
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, |derivWithin u (Icc 0 1) t| ≤ sqrt
      ((derivWithin c (Icc 0 1) t).ofLp 0 ^ 2 + ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) *
          (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2) := by
    intro t ht; rw [hdu t ht, ← sqrt_sq_eq_abs]
    refine sqrt_le_sqrt (le_add_of_nonneg_right ?_)
    exact sum_nonneg fun i _ => mul_nonneg (exp_pos _).le (sq_nonneg _)
  have hspd_int : IntegrableOn (fun t => sqrt ((derivWithin c (Icc 0 1) t).ofLp 0 ^ 2 +
        ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) *
          (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2)) (Icc 0 1) := by
    have hdc := hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hc0' := (pCLM (m + 1) 0).continuous.comp_continuousOn hc.continuousOn
    refine (continuous_sqrt.comp_continuousOn (ContinuousOn.add
      (((pCLM (m + 1) 0).continuous.comp_continuousOn hdc).pow 2)
      (continuousOn_finsetSum _ fun i _ => ContinuousOn.mul (continuous_exp.comp_continuousOn
          (continuousOn_const.mul ((W.smooth i).continuous.comp_continuousOn hc0')))
        (((pCLM (m + 1) i.succ).continuous.comp_continuousOn hdc).pow 2)
      ))).integrableOn_compact isCompact_Icc
  have hdu_int : IntegrableOn (fun t => |derivWithin u (Icc 0 1) t|) (Icc 0 1) :=
    ((hu.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).abs).integrableOn_compact
      isCompact_Icc
  have hint_le := setIntegral_mono_on hdu_int hspd_int measurableSet_Icc hpt
  have habs : |q.coords.ofLp 0 - p.coords.ofLp 0| = |u 1 - u 0| := by dsimp only [u]; rw [hc0, hc1]
  linarith

/-- Every multi-warped Riemannian manifold `WarpedSpace W` is a proper (and hence complete) metric
space. -/
instance instProperSpaceWarpedSpace : ProperSpace (WarpedSpace W) := by
  refine ⟨fun p r => ?_⟩
  by_cases hr : r < 0
  · rw [Metric.closedBall_eq_empty.mpr hr]
    exact isCompact_empty
  have hr0 : 0 ≤ r := le_of_not_gt hr
  let R : ℝ := r + 1
  have hR : 0 < R := by linarith
  let u₀ : ℝ := p.coords.ofLp 0
  have hM : ∀ i : Fin m, ∃ M : ℝ, ∀ u ∈ Icc (u₀ - R) (u₀ + R), W.w i u ≤ M := fun i => by
    obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith : u₀ - R ≤ u₀ + R)) (W.smooth i).continuous.continuousOn
    exact ⟨W.w i x, fun u hu => hx hu⟩
  choose M hM using hM
  let box : Set (Euc (m + 1)) := (EuclideanSpace.equiv (Fin (m + 1)) ℝ) ⁻¹'
      Set.pi Set.univ (Fin.cases (Icc (u₀ - R) (u₀ + R)) fun i : Fin m =>
        Icc (p.coords.ofLp i.succ - R * exp (M i)) (p.coords.ofLp i.succ + R * exp (M i)))
  have hbox_compact : IsCompact ((wChart W).symm '' box) := by
    refine IsCompact.image ?_ (wChart W).symm.continuous
    exact (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi (Fin.cases isCompact_Icc fun _ => isCompact_Icc))
  refine hbox_compact.of_isClosed_subset Metric.isClosed_closedBall fun q hq => ?_
  have hdist : dist p q < R := lt_of_le_of_lt (by rwa [dist_comm, ← mem_closedBall])
    (lt_add_one r)
  obtain ⟨c, hc, hc0, hc1, hlen⟩ := wCurve_lt W hdist
  let spd : ℝ → ℝ := fun t => sqrt ((derivWithin c (Icc 0 1) t).ofLp 0 ^ 2 +
      ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) * (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2)
  have hspd_int : IntegrableOn spd (Icc 0 1) := by
    have hdc := hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hc0' := (pCLM (m + 1) 0).continuous.comp_continuousOn hc.continuousOn
    refine (continuous_sqrt.comp_continuousOn (ContinuousOn.add
      (((pCLM (m + 1) 0).continuous.comp_continuousOn hdc).pow 2)
      (continuousOn_finsetSum _ fun i _ => ContinuousOn.mul (continuous_exp.comp_continuousOn
          (continuousOn_const.mul ((W.smooth i).continuous.comp_continuousOn hc0')))
        (((pCLM (m + 1) i.succ).continuous.comp_continuousOn hdc).pow 2)
      ))).integrableOn_compact isCompact_Icc
  have hcoord_deriv : ∀ (k : Fin (m + 1)) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      derivWithin (fun s => (c s).ofLp k) (Icc 0 1) t = (derivWithin c (Icc 0 1) t).ofLp k := by
    intro k t ht
    have hd := (hc.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    exact ((pCLM (m + 1) k).hasFDerivAt.comp_hasDerivWithinAt t hd).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
  have hu_in : ∀ t ∈ Icc (0 : ℝ) 1, (c t).ofLp 0 ∈ Icc (u₀ - R) (u₀ + R) := by
    intro t ht
    have hu : ContDiffOn ℝ 1 (fun s => (c s).ofLp 0) (Icc 0 1) :=
      (pCLM (m + 1) 0).contDiff.comp_contDiffOn hc
    have h1 := abs_sub_le_setIntegral_derivWithin hu le_rfl ht.1 ht.2
    have h2 : ∫ s in Icc 0 t, |derivWithin (fun τ => (c τ).ofLp 0) (Icc 0 1) s| ≤
        ∫ s in Icc (0 : ℝ) 1, spd s := by
      calc ∫ s in Icc 0 t, |derivWithin (fun τ => (c τ).ofLp 0) (Icc 0 1) s|
          ≤ ∫ s in Icc 0 t, spd s := by
            refine setIntegral_mono_on
              (((hu.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
                le_rfl).abs).integrableOn_compact isCompact_Icc |>.mono_set
                (Icc_subset_Icc le_rfl ht.2))
              (hspd_int.mono_set (Icc_subset_Icc le_rfl ht.2)) measurableSet_Icc fun s hs => ?_
            have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
            rw [hcoord_deriv 0 s hs', ← sqrt_sq_eq_abs]
            exact sqrt_le_sqrt (le_add_of_nonneg_right
              (sum_nonneg fun i _ => mul_nonneg (exp_pos _).le (sq_nonneg _)))
        _ ≤ ∫ s in Icc (0 : ℝ) 1, spd s :=
            setIntegral_mono_set hspd_int (Eventually.of_forall fun _ => sqrt_nonneg _)
              (Eventually.of_forall (Icc_subset_Icc le_rfl ht.2))
    have habs : |(c t).ofLp 0 - u₀| ≤ R := by
      have h0eq : (c 0).ofLp 0 = u₀ := by rw [hc0]
      rw [h0eq] at h1; exact (h1.trans h2).trans hlen.le
    rw [abs_le] at habs
    exact ⟨by linarith, by linarith⟩
  refine ⟨q.coords, ?_, by cases q; rfl⟩
  intro k _
  refine Fin.cases ?_ (fun i => ?_) k
  · have h1 := hu_in 1 ⟨zero_le_one, le_rfl⟩
    rw [hc1] at h1; exact h1
  · have hvi : ContDiffOn ℝ 1 (fun s => (c s).ofLp i.succ) (Icc 0 1) :=
      (pCLM (m + 1) i.succ).contDiff.comp_contDiffOn hc
    have h1 := abs_sub_le_setIntegral_derivWithin hvi le_rfl zero_le_one le_rfl
    have h2 : ∫ s in Icc (0 : ℝ) 1, |derivWithin (fun τ => (c τ).ofLp i.succ) (Icc 0 1) s| ≤
        ∫ s in Icc (0 : ℝ) 1, exp (M i) * spd s := by
      refine setIntegral_mono_on (((hvi.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
          le_rfl).abs).integrableOn_compact isCompact_Icc)
        (hspd_int.const_mul _) measurableSet_Icc fun s hs => ?_
      rw [hcoord_deriv i.succ s hs]
      have hwle : W.w i ((c s).ofLp 0) ≤ M i := hM i _ (hu_in s hs)
      have hexp : exp (-M i) ≤ exp (-W.w i ((c s).ofLp 0)) :=
        exp_le_exp.mpr (by linarith)
      have hterm : exp (-W.w i ((c s).ofLp 0)) * |(derivWithin c (Icc 0 1) s).ofLp i.succ| ≤
          spd s := by
        have hsq : (exp (-W.w i ((c s).ofLp 0)) *
            |(derivWithin c (Icc 0 1) s).ofLp i.succ|) ^ 2 =
            exp (-2 * W.w i ((c s).ofLp 0)) * (derivWithin c (Icc 0 1) s).ofLp i.succ ^ 2 := by
          rw [mul_pow, sq_abs, ← exp_nat_mul]
          congr 2
          ring
        rw [← sqrt_sq (mul_nonneg (exp_pos _).le (abs_nonneg _)), hsq]
        refine sqrt_le_sqrt ?_
        have hsing := Finset.single_le_sum (f := fun j : Fin m => exp (-2 * W.w j ((c s).ofLp 0)) *
            (derivWithin c (Icc 0 1) s).ofLp j.succ ^ 2)
          (fun j _ => mul_nonneg (exp_pos _).le (sq_nonneg _)) (Finset.mem_univ i)
        exact hsing.trans (le_add_of_nonneg_left (sq_nonneg _))
      have hmul : exp (-M i) * |(derivWithin c (Icc 0 1) s).ofLp i.succ| ≤ spd s :=
        (mul_le_r hexp (abs_nonneg _)).trans hterm
      calc |(derivWithin c (Icc 0 1) s).ofLp i.succ|
          = exp (M i) * (exp (-M i) * |(derivWithin c (Icc 0 1) s).ofLp i.succ|) := by
            rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
        _ ≤ exp (M i) * spd s := mul_le_l hmul (exp_pos _).le
    rw [integral_const_mul] at h2
    have habs : |q.coords.ofLp i.succ - p.coords.ofLp i.succ| ≤ R * exp (M i) := by
      have h0eq : (c 0).ofLp i.succ = p.coords.ofLp i.succ := by rw [hc0]
      have h1eq : (c 1).ofLp i.succ = q.coords.ofLp i.succ := by rw [hc1]
      rw [h0eq, h1eq] at h1
      have h3 : exp (M i) * ∫ s in Icc (0 : ℝ) 1, spd s ≤ R * exp (M i) := by
        rw [mul_comm (exp (M i))]; exact mul_le_r hlen.le (exp_pos _).le
      exact (h1.trans h2).trans h3
    rw [abs_le] at habs
    change q.coords.ofLp i.succ ∈ Icc (p.coords.ofLp i.succ - R * exp (M i))
        (p.coords.ofLp i.succ + R * exp (M i))
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-! #### Levi-Civita connection, sectional curvature, and Riemannian volume on `WarpedSpace` -/

/-- Christoffel bilinear operator on `ℝ^{m + 1}` for the diagonal warped metric of `W`. -/
noncomputable def wChr (u : ℝ) (ξ η : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (∑ i : Fin m, deriv (W.w i) u * exp (-2 * W.w i u) *
      (ξ.ofLp i.succ * η.ofLp i.succ)) • single 0 (1 : ℝ) +
    ∑ i : Fin m, (-deriv (W.w i) u * (ξ.ofLp 0 * η.ofLp i.succ + ξ.ofLp i.succ * η.ofLp 0)) •
      single i.succ (1 : ℝ)
lemma wChr_0 (u : ℝ) (ξ η : EuclideanSpace ℝ (Fin (m + 1))) : (wChr W u ξ η).ofLp 0 =
      ∑ i : Fin m, deriv (W.w i) u * exp (-2 * W.w i u) * (ξ.ofLp i.succ * η.ofLp i.succ) := by
  simp [wChr, Fin.succ_ne_zero]
lemma wChr_s (u : ℝ) (ξ η : Euc (m + 1)) (i : Fin m) : (wChr W u ξ η).ofLp i.succ =
      -deriv (W.w i) u * (ξ.ofLp 0 * η.ofLp i.succ + ξ.ofLp i.succ * η.ofLp 0) := by
  have hsum_ofLp : ∀ (f : Fin m → Euc (m + 1)) (k : Fin (m + 1)),
      (∑ j : Fin m, f j).ofLp k = ∑ j : Fin m, (f j).ofLp k := fun _ _ => by simp
  simp only [wChr, PiLp.add_apply, hsum_ofLp, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul, Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_add, Fin.succ_inj]
  rw [sum_eq_single i (fun j _ hji => by simp [hji.symm])
    (fun hi => (hi (Finset.mem_univ i)).elim)]
  simp
lemma wChr_sym (u : ℝ) (ξ η : Euc (m + 1)) : wChr W u ξ η = wChr W u η ξ := by
  ext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [wChr_0]; congr 1; ext i; ring
  · simp only [wChr_s]; ring

/-- `wChr W u (·) η` as a continuous linear map in the first slot `ξ`. -/
noncomputable def wChrC (u : ℝ) (η : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (∑ i : Fin m, (deriv (W.w i) u * exp (-2 * W.w i u) * η.ofLp i.succ) •
      (pCLM (m + 1) i.succ).smulRight (single 0 (1 : ℝ))) +
    ∑ i : Fin m, (-deriv (W.w i) u) • (η.ofLp i.succ • (pCLM (m + 1) 0) +
        η.ofLp 0 • (pCLM (m + 1) i.succ)).smulRight
        (single i.succ (1 : ℝ))
lemma wChrC_ap (u : ℝ) (ξ η : EuclideanSpace ℝ (Fin (m + 1))) : wChrC W u η ξ = wChr W u ξ η := by
  have hsum_ofLp : ∀ (f : Fin m → Euc (m + 1)) (k : Fin (m + 1)),
      (∑ j : Fin m, f j).ofLp k = ∑ j : Fin m, (f j).ofLp k := by
    intro f k; simp
  ext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [wChrC, add_apply, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, pCLM_ap, PiLp.add_apply, hsum_ofLp,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, wChr_0]
    have hzero : ∀ j : Fin m, (0 : Fin (m + 1)) ≠ j.succ := fun j => (Fin.succ_ne_zero j).symm
    simp only [↓reduceIte, mul_one, hzero, mul_zero, Finset.sum_const_zero, add_zero]
    exact sum_congr rfl fun j _ => by ring
  · simp only [wChrC, add_apply, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, pCLM_ap, PiLp.add_apply, hsum_ofLp,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, wChr_s,
      Fin.succ_ne_zero, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add, Fin.succ_inj]
    rw [sum_eq_single i (fun j _ hji => by simp [hji.symm])
      (fun hi => (hi (Finset.mem_univ i)).elim)]
    simp only [↓reduceIte, mul_one]; ring
lemma wChrC_add (u : ℝ) (η₁ η₂ : Euc (m + 1)) : wChrC W u (η₁ + η₂) =
      wChrC W u η₁ + wChrC W u η₂ := by
  ext ξ k; simp only [add_apply, wChrC_ap, PiLp.add_apply]
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [wChr_0, PiLp.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  · simp only [wChr_s, PiLp.add_apply]; ring
lemma wChrC_sm (u : ℝ) (a : ℝ) (η : Euc (m + 1)) : wChrC W u (a • η) = a • wChrC W u η := by
  ext ξ k; simp only [smul_apply, wChrC_ap, PiLp.smul_apply, smul_eq_mul]
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [wChr_0, PiLp.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  · simp only [wChr_s, PiLp.smul_apply, smul_eq_mul]; ring

/-- Coordinate representation `ℝ^{m+1} → ℝ^{m+1}` of a vector field on `WarpedSpace W`. -/
def wVec (σ : (p : WarpedSpace W) → TangentSpace (𝓡 (m + 1)) p)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  σ ⟨y⟩
private lemma wDiff_vec {σ : (p : WarpedSpace W) → TangentSpace (𝓡 (m + 1)) p} {p : WarpedSpace W}
    (hσ : MDifferentiableAt (𝓡 (m + 1)) ((𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))))
      (fun q : WarpedSpace W => (σ q : TangentBundle (𝓡 (m + 1)) (WarpedSpace W))) p) :
    DifferentiableAt ℝ (wVec W σ) p.coords := by
  rw [mdifferentiableAt_totalSpace] at hσ
  have h1 : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1))
      (fun q : WarpedSpace W => (σ q : Euc (m + 1))) p :=
    hσ.2.congr_of_eventuallyEq (Eventually.of_forall fun q => (wTriv_snd W p q (σ q)).symm)
  have h2 : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) (wVec W σ) p.coords :=
    h1.comp p.coords ((wSm_mk W).contMDiffAt.mdifferentiableAt (by simp))
  exact mdifferentiableAt_iff_differentiableAt.mp h2
private lemma warped_contDiff_vecCoord {X : (p : WarpedSpace W) → TangentSpace (𝓡 (m + 1)) p}
    (hX : IsSmoothVectorField (m + 1) X) :
    ContDiff ℝ ∞ (wVec W X) := by
  refine contMDiff_iff_contDiff.mp fun y => ?_
  have hx := hX.contMDiffAt (x := (⟨y⟩ : WarpedSpace W))
  rw [contMDiffAt_totalSpace] at hx
  have h1 : ContMDiffAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞
      (fun q : WarpedSpace W => (X q : Euc (m + 1))) ⟨y⟩ :=
    hx.2.congr_of_eventuallyEq (Eventually.of_forall fun q => (wTriv_snd W ⟨y⟩ q (X q)).symm)
  exact h1.comp y (wSm_mk W).contMDiffAt
lemma wCov_isCov : IsCovariantDerivativeOn (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin (m + 1)))
    (I := 𝓡 (m + 1)) (V := (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _))
    (fun σ p => fderiv ℝ (wVec W σ) p.coords + wChrC W (p.coords.ofLp 0) (σ p)) Set.univ := by
    refine ⟨fun {σ σ' p} hσ hσ' _ => ?_, fun {σ g p} hσ hg _ => ?_⟩
    · have hadd : wVec W (σ + σ') = wVec W σ + wVec W σ' := rfl
      have hfd := fderiv_add (wDiff_vec W hσ) (wDiff_vec W hσ')
      let s1 : Euc (m + 1) := σ p
      let s2 : Euc (m + 1) := σ' p
      change fderiv ℝ (wVec W (σ + σ')) p.coords + wChrC W (p.coords.ofLp 0) (s1 + s2) =
        (fderiv ℝ (wVec W σ) p.coords + wChrC W (p.coords.ofLp 0) s1) +
          (fderiv ℝ (wVec W σ') p.coords + wChrC W (p.coords.ofLp 0) s2)
      rw [hadd, hfd, wChrC_add]; abel
    · have dσ := wDiff_vec W hσ
      let gc : Euc (m + 1) → ℝ := fun y => g ⟨y⟩
      have dgc : DifferentiableAt ℝ gc p.coords := mdifferentiableAt_iff_differentiableAt.mp
          (hg.comp p.coords ((wSm_mk W).contMDiffAt.mdifferentiableAt (by simp)))
      have hsm_eq : wVec W (g • σ) = fun y => gc y • wVec W σ y := rfl
      ext ξ k
      let v : Euc (m + 1) := ξ
      let s0 : Euc (m + 1) := σ p
      have hfd : fderiv ℝ (fun y => gc y • wVec W σ y) p.coords v =
          gc p.coords • fderiv ℝ (wVec W σ) p.coords v + (fderiv ℝ gc p.coords v) • s0 := by
        have h := congrArg (fun L => L v) (fderiv_smul dgc dσ)
        change fderiv ℝ (fun y => gc y • wVec W σ y) p.coords v =
          gc p.coords • fderiv ℝ (wVec W σ) p.coords v + (fderiv ℝ gc p.coords v) • s0 at h
        exact h
      let dg : ℝ := mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p ξ
      have hmf : dg = fderiv ℝ gc p.coords v := wMfd_real W dgc ξ
      let gs0 : Euc (m + 1) := g p • s0
      have hchr : wChrC W (p.coords.ofLp 0) gs0 v = g p • wChrC W (p.coords.ofLp 0) s0 v := by
        dsimp only [gs0]; rw [wChrC_sm, smul_apply]
      have hgoal : fderiv ℝ (wVec W (g • σ)) p.coords v + wChrC W (p.coords.ofLp 0) gs0 v =
        g p • (fderiv ℝ (wVec W σ) p.coords v + wChrC W (p.coords.ofLp 0) s0 v) + dg • s0 := by
        have hgcp : gc p.coords = g p := rfl
        rw [hsm_eq, hfd, hchr, hmf, hgcp, smul_add]; abel
      exact congrArg (fun z : Euc (m + 1) => z.ofLp _) hgoal

/-- The explicit Levi-Civita covariant derivative on `WarpedSpace W`. -/
noncomputable def warpedCovariantDerivative :
    CovariantDerivative (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) where
  toFun σ p := fderiv ℝ (wVec W σ) p.coords + wChrC W (p.coords.ofLp 0) (σ p)
  isCovariantDerivativeOnUniv := wCov_isCov W
lemma wCov_ap (σ : (p : WarpedSpace W) → TangentSpace (𝓡 (m + 1)) p)
    (p : WarpedSpace W) (ξ : TangentSpace (𝓡 (m + 1)) p) :
    (warpedCovariantDerivative W σ p ξ : EuclideanSpace ℝ (Fin (m + 1))) =
      fderiv ℝ (wVec W σ) p.coords (ξ : EuclideanSpace ℝ (Fin (m + 1))) + wChr W (p.coords.ofLp 0)
          (ξ : EuclideanSpace ℝ (Fin (m + 1))) (σ p : EuclideanSpace ℝ (Fin (m + 1))) :=
  congrArg₂ (· + ·) rfl (wChrC_ap W (p.coords.ofLp 0)
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) (σ p : EuclideanSpace ℝ (Fin (m + 1))))
lemma warped_mlieBracket_eq (X Y : (p : WarpedSpace W) → TangentSpace (𝓡 (m + 1)) p)
    (p : WarpedSpace W) :
    (VectorField.mlieBracket (𝓡 (m + 1)) X Y p : EuclideanSpace ℝ (Fin (m + 1))) =
      fderiv ℝ (wVec W Y) p.coords (X p) - fderiv ℝ (wVec W X) p.coords (Y p) := by
  have hpb_mk : ∀ Z : (q : WarpedSpace W) → TangentSpace (𝓡 (m + 1)) q, (fun y : Euc (m + 1) =>
        (VectorField.mpullback (𝓡 (m + 1)) (𝓡 (m + 1))
          (fun z : Euc (m + 1) => (⟨z⟩ : WarpedSpace W)) Z y :
          Euc (m + 1))) =
      wVec W Z := by
    intro Z
    funext y
    have hid : (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (fun z : Euc (m + 1) => (⟨z⟩ : WarpedSpace W)) y :
        Euc (m + 1) →L[ℝ] Euc (m + 1)) =
        ContinuousLinearMap.id ℝ (Euc (m + 1)) :=
      ContinuousLinearMap.ext fun v => warped_mfderiv_mk_apply W y v
    have hinv : ∀ (L : Euc (m + 1) →L[ℝ] Euc (m + 1)) (w : Euc (m + 1)),
        L = ContinuousLinearMap.id ℝ (Euc (m + 1)) → L.inverse w = w := by
      intro L w hL; rw [hL, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]
    exact hinv _ (Z ⟨y⟩) hid
  have hpb_co : ∀ (V : (y : Euc (m + 1)) → TangentSpace (𝓡 (m + 1)) y),
      (VectorField.mpullback (𝓡 (m + 1)) (𝓡 (m + 1)) (fun q : WarpedSpace W => q.coords) V p :
        Euc (m + 1)) =
      (V p.coords : Euc (m + 1)) := by
    intro V
    have hid : (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (fun q : WarpedSpace W => q.coords) p :
        Euc (m + 1) →L[ℝ] Euc (m + 1)) =
        ContinuousLinearMap.id ℝ (Euc (m + 1)) :=
      ContinuousLinearMap.ext fun v => warped_mfderiv_coords_apply W p v
    have hinv : ∀ (L : Euc (m + 1) →L[ℝ] Euc (m + 1)) (w : Euc (m + 1)),
        L = ContinuousLinearMap.id ℝ (Euc (m + 1)) → L.inverse w = w := by
      intro L w hL; rw [hL, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]
    exact hinv _ (V p.coords) hid
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_def]
  have hpull := hpb_co (fun y => VectorField.lieBracketWithin ℝ
    (fun z => (VectorField.mpullback (𝓡 (m + 1)) (𝓡 (m + 1))
      (fun w : Euc (m + 1) => (⟨w⟩ : WarpedSpace W)) X z :
      Euc (m + 1)))
    (fun z => (VectorField.mpullback (𝓡 (m + 1)) (𝓡 (m + 1))
      (fun w : Euc (m + 1) => (⟨w⟩ : WarpedSpace W)) Y z :
      Euc (m + 1)))
    Set.univ y)
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
    Function.comp_id, OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.preimage_univ, Set.univ_inter, VectorField.mpullbackWithin_univ]
  refine hpull.trans ?_
  have hbr_eq : VectorField.lieBracketWithin ℝ
      (fun z => (VectorField.mpullback (𝓡 (m + 1)) (𝓡 (m + 1))
        (fun w : Euc (m + 1) => (⟨w⟩ : WarpedSpace W)) X z :
        Euc (m + 1)))
      (fun z => (VectorField.mpullback (𝓡 (m + 1)) (𝓡 (m + 1))
        (fun w : Euc (m + 1) => (⟨w⟩ : WarpedSpace W)) Y z :
        Euc (m + 1)))
      Set.univ p.coords =
      VectorField.lieBracketWithin ℝ (wVec W X) (wVec W Y) Set.univ p.coords := by
    rw [hpb_mk X, hpb_mk Y]
  exact hbr_eq.trans (by rw [VectorField.lieBracketWithin_univ]; rfl)

/-- `warpedCovariantDerivative W` is the Levi-Civita connection of `WarpedSpace W` (both
metric-compatible and torsion-free). -/
theorem warpedCovariantDerivative_isLeviCivita :
    IsLeviCivitaConnection (m + 1) (warpedCovariantDerivative W) := by
  let _ : IsContMDiffRiemannianBundle (𝓡 (m + 1)) 1 (EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  refine ⟨?_, ?_⟩
  · rw [CovariantDerivative.isMetricCompatible_iff]
    intro p X σ τ _ hσ hτ
    have dσ := wDiff_vec W hσ
    have dτ := wDiff_vec W hτ
    let y : Euc (m + 1) := p.coords
    let u : ℝ := y.ofLp 0
    let ξ : Euc (m + 1) := X p
    let s : Euc (m + 1) := σ p
    let t : Euc (m + 1) := τ p
    let ds : Euc (m + 1) := fderiv ℝ (wVec W σ) y ξ
    let dt : Euc (m + 1) := fderiv ℝ (wVec W τ) y ξ
    let F : Euc (m + 1) → ℝ := fun z => (wVec W σ z).ofLp 0 * (wVec W τ z).ofLp 0 +
        ∑ i : Fin m, exp (-2 * W.w i (z.ofLp 0)) *
          ((wVec W σ z).ofLp i.succ * (wVec W τ z).ofLp i.succ)
    have hcoord_hd : ∀ (f : Euc (m + 1) → Euc (m + 1))
        (hf : DifferentiableAt ℝ f y) (k : Fin (m + 1)),
        HasFDerivAt (fun z => (f z).ofLp k) ((pCLM (m + 1) k).comp (fderiv ℝ f y)) y :=
      fun f hf k => (pCLM (m + 1) k).hasFDerivAt.comp y hf.hasFDerivAt
    have hexp_hd : ∀ i : Fin m, HasFDerivAt (fun z : Euc (m + 1) => exp (-2 * W.w i (z.ofLp 0)))
        ((-2 * deriv (W.w i) u * exp (-2 * W.w i u)) • pCLM (m + 1) 0) y := by
      intro i
      have hw : HasDerivAt (W.w i) (deriv (W.w i) u) u :=
        ((W.smooth i).differentiable (by simp) u).hasDerivAt
      have h1 : HasDerivAt (fun r => exp (-2 * W.w i r))
          (exp (-2 * W.w i u) * (-2 * deriv (W.w i) u)) u :=
        (hw.const_mul (-2)).exp
      have h2 := h1.comp_hasFDerivAt y (pCLM (m + 1) 0).hasFDerivAt
      refine h2.congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul]; ring
    have hF_sum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hexp_hd i).mul ((hcoord_hd _ dσ i.succ).mul (hcoord_hd _ dτ i.succ))
    have hF_hd := ((hcoord_hd _ dσ 0).mul (hcoord_hd _ dτ 0)).add hF_sum
    have hF_eq : F = _ := rfl
    have hF_val : fderiv ℝ F y ξ = (ds.ofLp 0 * t.ofLp 0 + s.ofLp 0 * dt.ofLp 0) +
          ∑ i : Fin m, ((-2 * deriv (W.w i) u * exp (-2 * W.w i u) * ξ.ofLp 0) *
              (s.ofLp i.succ * t.ofLp i.succ) +
            exp (-2 * W.w i u) *
              (ds.ofLp i.succ * t.ofLp i.succ + s.ofLp i.succ * dt.ofLp i.succ)) := by
      have hf := congrArg (fun L => L ξ) hF_hd.fderiv
      have hfeq : fderiv ℝ F y = _ := hF_hd.fderiv
      rw [hfeq]
      have _ := hf
      have _ := hF_eq
      simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
        pCLM_ap, smul_eq_mul]
      have hsy : wVec W σ y = s := rfl
      have hty : wVec W τ y = t := rfl
      have hdsy : fderiv ℝ (wVec W σ) y ξ = ds := rfl
      have hdty : fderiv ℝ (wVec W τ) y ξ = dt := rfl
      have huy : y.ofLp 0 = u := rfl
      simp only [hsy, hty, hdsy, hdty, huy]
      congr 1
      · ring
      · refine sum_congr rfl fun i _ => ?_
        change exp (-2 * W.w i u) * (s.ofLp i.succ * dt.ofLp i.succ +
            t.ofLp i.succ * ds.ofLp i.succ) +
          (s.ofLp i.succ * t.ofLp i.succ) *
            ((-2 * deriv (W.w i) u * exp (-2 * W.w i u)) * ξ.ofLp 0) = _
        ring
    have hmf : (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ)
        (fun q => @inner ℝ (TangentSpace (𝓡 (m + 1)) q) _ (σ q) (τ q)) p (X p) : ℝ) =
        fderiv ℝ F y ξ := by
      have hgc : (fun z : Euc (m + 1) =>
          @inner ℝ (TangentSpace (𝓡 (m + 1)) (⟨z⟩ : WarpedSpace W)) _ (σ ⟨z⟩) (τ ⟨z⟩)) = F := by
        ext z; exact wInner W ⟨z⟩ (σ ⟨z⟩) (τ ⟨z⟩)
      have hFdiff : DifferentiableAt ℝ F y := hF_hd.differentiableAt.congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
      have h := wMfd_real W (g := fun q => @inner ℝ (TangentSpace (𝓡 (m + 1)) q) _ (σ q) (τ q))
        (by rw [hgc]; exact hFdiff) (X p)
      rwa [hgc] at h
    change (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ)
        (fun q => @inner ℝ (TangentSpace (𝓡 (m + 1)) q) _ (σ q) (τ q)) p (X p) : ℝ) =
      @inner ℝ (TangentSpace (𝓡 (m + 1)) p) _ (warpedCovariantDerivative W σ p (X p)) (τ p) +
        @inner ℝ (TangentSpace (𝓡 (m + 1)) p) _ (σ p) (warpedCovariantDerivative W τ p (X p))
    rw [hmf, hF_val, wInner W p (warpedCovariantDerivative W σ p (X p)) (τ p),
      wInner W p (σ p) (warpedCovariantDerivative W τ p (X p)),
      wCov_ap, wCov_ap]
    have hsp : (σ p : Euc (m + 1)) = s := rfl
    have htp : (τ p : Euc (m + 1)) = t := rfl
    have hxp : (X p : Euc (m + 1)) = ξ := rfl
    have hdsy : fderiv ℝ (wVec W σ) p.coords ξ = ds := rfl
    have hdty : fderiv ℝ (wVec W τ) p.coords ξ = dt := rfl
    have huy : p.coords.ofLp 0 = u := rfl
    simp only [hsp, htp, hxp, hdsy, hdty, huy, PiLp.add_apply, wChr_0, wChr_s]
    have hspl : ((ds.ofLp 0 + ∑ i : Fin m, deriv (W.w i) u * exp (-2 * W.w i u) *
            (ξ.ofLp i.succ * s.ofLp i.succ)) * t.ofLp 0 +
          ∑ i : Fin m, exp (-2 * W.w i u) *
            ((ds.ofLp i.succ + -deriv (W.w i) u * (ξ.ofLp 0 * s.ofLp i.succ +
              ξ.ofLp i.succ * s.ofLp 0)) * t.ofLp i.succ)) +
        (s.ofLp 0 * (dt.ofLp 0 + ∑ i : Fin m, deriv (W.w i) u * exp (-2 * W.w i u) *
            (ξ.ofLp i.succ * t.ofLp i.succ)) +
          ∑ i : Fin m, exp (-2 * W.w i u) *
            (s.ofLp i.succ * (dt.ofLp i.succ + -deriv (W.w i) u * (ξ.ofLp 0 * t.ofLp i.succ +
              ξ.ofLp i.succ * t.ofLp 0)))) =
        (ds.ofLp 0 * t.ofLp 0 + s.ofLp 0 * dt.ofLp 0) +
          ∑ i : Fin m, ((-2 * deriv (W.w i) u * exp (-2 * W.w i u) * ξ.ofLp 0) *
              (s.ofLp i.succ * t.ofLp i.succ) +
            exp (-2 * W.w i u) *
              (ds.ofLp i.succ * t.ofLp i.succ + s.ofLp i.succ * dt.ofLp i.succ)) := by
      have hrw : (∑ i : Fin m, deriv (W.w i) u * exp (-2 * W.w i u) *
              (ξ.ofLp i.succ * s.ofLp i.succ)) * t.ofLp 0 +
          s.ofLp 0 * (∑ i : Fin m, deriv (W.w i) u * exp (-2 * W.w i u) *
              (ξ.ofLp i.succ * t.ofLp i.succ)) +
          (∑ i : Fin m, exp (-2 * W.w i u) *
              ((ds.ofLp i.succ + -deriv (W.w i) u * (ξ.ofLp 0 * s.ofLp i.succ +
                ξ.ofLp i.succ * s.ofLp 0)) * t.ofLp i.succ)) +
          (∑ i : Fin m, exp (-2 * W.w i u) *
              (s.ofLp i.succ * (dt.ofLp i.succ + -deriv (W.w i) u * (ξ.ofLp 0 * t.ofLp i.succ +
                ξ.ofLp i.succ * t.ofLp 0)))) =
          ∑ i : Fin m, ((-2 * deriv (W.w i) u * exp (-2 * W.w i u) * ξ.ofLp 0) *
              (s.ofLp i.succ * t.ofLp i.succ) +
            exp (-2 * W.w i u) *
              (ds.ofLp i.succ * t.ofLp i.succ + s.ofLp i.succ * dt.ofLp i.succ)) := by
        rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      linarith
    exact hspl.symm
  · rw [CovariantDerivative.torsion_eq_zero_iff]
    intro X Y p _ _
    change (warpedCovariantDerivative W Y p (X p) -
        warpedCovariantDerivative W X p (Y p) : EuclideanSpace ℝ (Fin (m + 1))) =
      (VectorField.mlieBracket (𝓡 (m + 1)) X Y p : Euc (m + 1))
    have h1 := wCov_ap W Y p (X p)
    have h2 := wCov_ap W X p (Y p)
    have hsub : (warpedCovariantDerivative W Y p (X p) -
        warpedCovariantDerivative W X p (Y p) : EuclideanSpace ℝ (Fin (m + 1))) =
      (warpedCovariantDerivative W Y p (X p) : EuclideanSpace ℝ (Fin (m + 1))) -
        (warpedCovariantDerivative W X p (Y p) : EuclideanSpace ℝ (Fin (m + 1))) := rfl
    rw [hsub, h1, h2, wChr_sym W (p.coords.ofLp 0) (Y p) (X p), warped_mlieBracket_eq]; abel

/-- Exact sectional-curvature identity for multi-warped manifolds `WarpedSpace W`. -/
theorem warped_sectionalCurvature_eq (X Y : (p : WarpedSpace W) → TangentSpace (𝓡 (m + 1)) p)
    (hX : IsSmoothVectorField (m + 1) X) (hY : IsSmoothVectorField (m + 1) Y)
    (p : WarpedSpace W) :
    let u : ℝ := p.coords.ofLp 0
    let ξ : EuclideanSpace ℝ (Fin (m + 1)) := X p
    let η : EuclideanSpace ℝ (Fin (m + 1)) := Y p
    @inner ℝ (TangentSpace (𝓡 (m + 1)) p) _
        (riemannCurvature (m + 1) (warpedCovariantDerivative W) X Y Y p) (X p) =
      (∑ i : Fin m, (deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * exp (-2 * W.w i u) *
          (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) ^ 2) -
        (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          (deriv (W.w i) u * deriv (W.w j) u) * exp (-2 * W.w i u) * exp (-2 * W.w j u) *
            (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2 := by
  intro u ξ η
  let E := Euc (m + 1)
  let y : E := p.coords
  let fX : E → E := wVec W X
  let fY : E → E := wVec W Y
  have cX : ContDiff ℝ ∞ fX := warped_contDiff_vecCoord W hX
  have cY : ContDiff ℝ ∞ fY := warped_contDiff_vecCoord W hY
  have cY2 : ContDiff ℝ 2 fY := cY.of_le (WithTop.coe_le_coe.mpr le_top)
  have cX1 : ContDiff ℝ 1 fX := cX.of_le (WithTop.coe_le_coe.mpr le_top)
  have dX : DifferentiableAt ℝ fX y := cX1.differentiable one_ne_zero y
  have dY : DifferentiableAt ℝ fY y := cY2.differentiable (by norm_num) y
  have d2Y : DifferentiableAt ℝ (fderiv ℝ fY) y :=
    (cY2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
  let dΓ : ℝ → E → E := fun du a =>
    (du * ∑ i : Fin m, (deriv (deriv (W.w i)) u - 2 * deriv (W.w i) u ^ 2) *
        exp (-2 * W.w i u) * (a.ofLp i.succ * η.ofLp i.succ)) •
        single 0 (1 : ℝ) +
      ∑ i : Fin m, (du * (-deriv (deriv (W.w i)) u *
          (a.ofLp 0 * η.ofLp i.succ + a.ofLp i.succ * η.ofLp 0))) •
        single i.succ (1 : ℝ)
  have hchr_fderiv : ∀ (fA : E → E), DifferentiableAt ℝ fA y → ∀ v : E,
      fderiv ℝ (fun z : E => wChr W (z.ofLp 0) (fA z) (fY z)) y v = dΓ (v.ofLp 0) (fA y) +
          wChr W u (fderiv ℝ fA y v) η +
          wChr W u (fA y) (fderiv ℝ fY y v) := by
    intro fA dA v
    have hcoord : ∀ (f : E → E), DifferentiableAt ℝ f y → ∀ k : Fin (m + 1),
        HasFDerivAt (fun z => (f z).ofLp k) ((pCLM (m + 1) k).comp (fderiv ℝ f y)) y :=
      fun f df k => (pCLM (m + 1) k).hasFDerivAt.comp y df.hasFDerivAt
    have hwi' : ∀ i : Fin m, HasFDerivAt (fun z : E => deriv (W.w i) (z.ofLp 0))
        (deriv (deriv (W.w i)) u • pCLM (m + 1) 0) y := fun i => by
      have hd : HasDerivAt (deriv (W.w i)) (deriv (deriv (W.w i)) u) u :=
        (((W.smooth i).iterate_deriv 1).differentiable (by simp) u).hasDerivAt
      exact hd.comp_hasFDerivAt y (pCLM (m + 1) 0).hasFDerivAt
    have hcoef0 : ∀ i : Fin m,
        HasFDerivAt (fun z : E => deriv (W.w i) (z.ofLp 0) * exp (-2 * W.w i (z.ofLp 0)))
          (((deriv (deriv (W.w i)) u - 2 * deriv (W.w i) u ^ 2) * exp (-2 * W.w i u)) •
            pCLM (m + 1) 0) y := fun i => by
      have hw : HasDerivAt (W.w i) (deriv (W.w i) u) u :=
        ((W.smooth i).differentiable (by simp) u).hasDerivAt
      have hexp := (HasDerivAt.exp (hw.const_mul (-2))).comp_hasFDerivAt y
        (pCLM (m + 1) 0).hasFDerivAt
      refine ((hwi' i).mul hexp).congr_fderiv ?_
      ext z
      have huy : y.ofLp 0 = u := rfl
      simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, pCLM_ap, huy]; ring
    ext k
    refine Fin.cases ?_ (fun i => ?_) k
    · have hfn : (fun z : E => (wChr W (z.ofLp 0) (fA z) (fY z)).ofLp 0) =
          fun z => ∑ j : Fin m, (deriv (W.w j) (z.ofLp 0) * exp (-2 * W.w j (z.ofLp 0))) *
            ((fA z).ofLp j.succ * (fY z).ofLp j.succ) := by
        ext z; exact wChr_0 W _ _ _
      have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
        (hcoef0 j).mul ((hcoord fA dA j.succ).mul (hcoord fY dY j.succ))
      have hcomp : (fderiv ℝ (fun z : E => wChr W (z.ofLp 0) (fA z) (fY z)) y v).ofLp 0 =
          fderiv ℝ (fun z : E => (wChr W (z.ofLp 0) (fA z) (fY z)).ofLp 0) y v := by
        have hd_all : DifferentiableAt ℝ (fun z : E => wChr W (z.ofLp 0) (fA z) (fY z)) y := by
          unfold wChr
          refine DifferentiableAt.add ?_ (DifferentiableAt.fun_sum fun j _ => ?_)
          · exact hsum.differentiableAt.smul_const (single (0 : Fin (m + 1)) (1 : ℝ))
          · refine DifferentiableAt.smul_const ?_ (single j.succ (1 : ℝ))
            exact ((hwi' j).neg.mul (((hcoord fA dA 0).mul (hcoord fY dY j.succ)).add
              ((hcoord fA dA j.succ).mul (hcoord fY dY 0)))).differentiableAt
        exact (congrArg (fun L => L v)
          (((pCLM (m + 1) 0).hasFDerivAt (x := wChr W u (fA y) η)).comp y
            hd_all.hasFDerivAt).fderiv).symm
      have hsf : fderiv ℝ (fun z : E => ∑ j : Fin m,
          (deriv (W.w j) (z.ofLp 0) * exp (-2 * W.w j (z.ofLp 0))) *
            ((fA z).ofLp j.succ * (fY z).ofLp j.succ)) y = _ := hsum.fderiv
      have hdΓ0 : (dΓ (v.ofLp 0) (fA y)).ofLp 0 =
          v.ofLp 0 * ∑ j : Fin m, (deriv (deriv (W.w j)) u - 2 * deriv (W.w j) u ^ 2) *
            exp (-2 * W.w j u) * ((fA y).ofLp j.succ * η.ofLp j.succ) := by
        have hsum0 : ∀ (s : Finset (Fin m)) (g : Fin m → Euc (m + 1)),
            (∑ j ∈ s, g j).ofLp 0 = ∑ j ∈ s, (g j).ofLp 0 := by
          intro s g; induction s using Finset.induction_on with
          | empty => rfl
          | insert a s has ih =>
            rw [sum_insert has, sum_insert has]; exact congrArg ((g a).ofLp 0 + ·) ih
        have hadd0 : ∀ p q : E, (p + q).ofLp 0 = p.ofLp 0 + q.ofLp 0 := fun _ _ => rfl
        have hsm0 : ∀ (r : ℝ) (p : E), (r • p).ofLp 0 = r * p.ofLp 0 := fun _ _ => rfl
        have hsing0 : (single (0 : Fin (m + 1)) (1 : ℝ)).ofLp 0 = 1 := by
          rw [PiLp.single_apply, if_pos rfl]
        have hsings : ∀ j : Fin m,
            (single j.succ (1 : ℝ) : E).ofLp 0 = 0 := fun j => by
          rw [PiLp.single_apply, if_neg (Fin.succ_ne_zero j).symm]
        dsimp only [dΓ]
        rw [hadd0, hsm0, hsing0, mul_one, hsum0, sum_eq_zero (fun j _ =>
            (hsm0 _ _).trans (by rw [hsings j, mul_zero])), add_zero]
      rw [hcomp, hfn, hsf]
      change _ = (dΓ (v.ofLp 0) (fA y)).ofLp 0 + (wChr W u (fderiv ℝ fA y v) η).ofLp 0 +
        (wChr W u (fA y) (fderiv ℝ fY y v)).ofLp 0
      rw [hdΓ0, wChr_0, wChr_0, sum_apply, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, pCLM_ap,
        smul_eq_mul, Pi.mul_apply]
      have hfYy : fY y = η := rfl
      have huy : y.ofLp 0 = u := rfl
      have hp0 : (pCLM (m + 1) 0) v = v.ofLp 0 := rfl
      rw [hfYy, huy, hp0]; ring
    · have hfn : (fun z : E => (wChr W (z.ofLp 0) (fA z) (fY z)).ofLp i.succ) =
          fun z => -deriv (W.w i) (z.ofLp 0) *
            ((fA z).ofLp 0 * (fY z).ofLp i.succ + (fA z).ofLp i.succ * (fY z).ofLp 0) := by
        ext z; exact wChr_s W _ _ _ i
      have hterm := (hwi' i).neg.mul (((hcoord fA dA 0).mul (hcoord fY dY i.succ)).add
        ((hcoord fA dA i.succ).mul (hcoord fY dY 0)))
      have hd_all : DifferentiableAt ℝ (fun z : E => wChr W (z.ofLp 0) (fA z) (fY z)) y := by
        unfold wChr
        refine DifferentiableAt.add ?_ (DifferentiableAt.fun_sum fun j _ => ?_)
        · refine DifferentiableAt.smul_const ?_ _
          exact (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
            (hcoef0 j).mul ((hcoord fA dA j.succ).mul (hcoord fY dY j.succ))).differentiableAt
        · refine DifferentiableAt.smul_const ?_ _
          exact ((hwi' j).neg.mul (((hcoord fA dA 0).mul (hcoord fY dY j.succ)).add
            ((hcoord fA dA j.succ).mul (hcoord fY dY 0)))).differentiableAt
      have hcomp : (fderiv ℝ (fun z : E => wChr W (z.ofLp 0) (fA z) (fY z)) y v).ofLp i.succ =
          fderiv ℝ (fun z : E => (wChr W (z.ofLp 0) (fA z) (fY z)).ofLp i.succ) y v :=
        (congrArg (fun L => L v) (((pCLM (m + 1) i.succ).hasFDerivAt
            (x := wChr W u (fA y) η)).comp y hd_all.hasFDerivAt).fderiv).symm
      have htf : fderiv ℝ (fun z : E => -deriv (W.w i) (z.ofLp 0) *
          ((fA z).ofLp 0 * (fY z).ofLp i.succ + (fA z).ofLp i.succ * (fY z).ofLp 0)) y = _ :=
        hterm.fderiv
      have hdΓi : (dΓ (v.ofLp 0) (fA y)).ofLp i.succ = v.ofLp 0 * (-deriv (deriv (W.w i)) u *
            ((fA y).ofLp 0 * η.ofLp i.succ + (fA y).ofLp i.succ * η.ofLp 0)) := by
        have hsums : ∀ (s : Finset (Fin m)) (g : Fin m → Euc (m + 1)),
            (∑ j ∈ s, g j).ofLp i.succ = ∑ j ∈ s, (g j).ofLp i.succ := by
          intro s g; induction s using Finset.induction_on with
          | empty => rfl
          | insert a s has ih =>
            rw [sum_insert has, sum_insert has]; exact congrArg ((g a).ofLp i.succ + ·) ih
        change _ * (single (0 : Fin (m + 1)) (1 : ℝ)).ofLp i.succ +
          (∑ j : Fin m, _ • (single j.succ (1 : ℝ) : Euc (m + 1))).ofLp i.succ = _
        rw [PiLp.single_apply, if_neg (Fin.succ_ne_zero i), mul_zero, zero_add, hsums,
          sum_eq_single i (fun j _ hji => by
            change _ * (single j.succ (1 : ℝ)).ofLp i.succ = 0
            rw [PiLp.single_apply, if_neg (fun h => hji (Fin.succ_inj.mp h.symm)), mul_zero])
            (fun hi => (hi (Finset.mem_univ i)).elim)]
        change _ * (single i.succ (1 : ℝ)).ofLp i.succ = _
        rw [PiLp.single_apply, if_pos rfl, mul_one]
      rw [hcomp, hfn, htf]
      change _ = (dΓ (v.ofLp 0) (fA y)).ofLp i.succ + (wChr W u (fderiv ℝ fA y v) η).ofLp i.succ +
        (wChr W u (fA y) (fderiv ℝ fY y v)).ofLp i.succ
      rw [hdΓi, wChr_s, wChr_s]
      simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        pCLM_ap, smul_eq_mul, Pi.mul_apply, Pi.add_apply, Pi.neg_apply]
      have hfYy : fY y = η := rfl
      have huy : y.ofLp 0 = u := rfl
      have hp0 : (pCLM (m + 1) 0) v = v.ofLp 0 := rfl
      rw [hfYy, huy, hp0]; ring
  have hR_alg : (riemannCurvature (m + 1) (warpedCovariantDerivative W) X Y Y p : E) =
      (dΓ (ξ.ofLp 0) η - dΓ (η.ofLp 0) ξ) + (wChr W u ξ (wChr W u η η) -
          wChr W u η (wChr W u ξ η)) := by
    have hYY : wVec W (fun q => warpedCovariantDerivative W Y q (Y q)) =
        fun z => fderiv ℝ fY z (fY z) + wChr W (z.ofLp 0) (fY z) (fY z) := by
      ext z k; exact congrArg (fun v : E => v.ofLp k) (wCov_ap W Y ⟨z⟩ (Y ⟨z⟩))
    have hXY : wVec W (fun q => warpedCovariantDerivative W Y q (X q)) =
        fun z => fderiv ℝ fY z (fX z) + wChr W (z.ofLp 0) (fX z) (fY z) := by
      ext z k; exact congrArg (fun v : E => v.ofLp k) (wCov_ap W Y ⟨z⟩ (X ⟨z⟩))
    have hd1 := d2Y.hasFDerivAt.clm_apply dY.hasFDerivAt
    have hd2 := d2Y.hasFDerivAt.clm_apply dX.hasFDerivAt
    have hdΓY : DifferentiableAt ℝ (fun z : E => wChr W (z.ofLp 0) (fY z) (fY z)) y := by
      unfold wChr
      refine DifferentiableAt.add ?_ (DifferentiableAt.fun_sum fun j _ => ?_)
      · refine DifferentiableAt.smul_const (DifferentiableAt.fun_sum fun j _ => ?_) _
        have h0 : DifferentiableAt ℝ (fun z : E => z.ofLp 0) y := (pCLM (m + 1) 0).differentiableAt
        have hw1 : DifferentiableAt ℝ (deriv (W.w j)) u :=
          ((W.smooth j).iterate_deriv 1).differentiable (by simp) u
        have hw0 : DifferentiableAt ℝ (W.w j) u := (W.smooth j).differentiable (by simp) u
        have hj : DifferentiableAt ℝ (fun z : E => (fY z).ofLp j.succ) y :=
          (pCLM (m + 1) j.succ).differentiableAt.comp y dY
        exact ((hw1.comp y h0).mul (Real.differentiable_exp.differentiableAt.comp y
          ((hw0.comp y h0).const_mul (-2)))).mul (hj.mul hj)
      · refine DifferentiableAt.smul_const ?_ _
        have h0 : DifferentiableAt ℝ (fun z : E => z.ofLp 0) y := (pCLM (m + 1) 0).differentiableAt
        have hw1 : DifferentiableAt ℝ (deriv (W.w j)) u :=
          ((W.smooth j).iterate_deriv 1).differentiable (by simp) u
        have hj : DifferentiableAt ℝ (fun z : E => (fY z).ofLp j.succ) y :=
          (pCLM (m + 1) j.succ).differentiableAt.comp y dY
        have hy0 : DifferentiableAt ℝ (fun z : E => (fY z).ofLp 0) y :=
          (pCLM (m + 1) 0).differentiableAt.comp y dY
        exact (hw1.comp y h0).neg.mul ((hy0.mul hj).add (hj.mul hy0))
    have hdΓX : DifferentiableAt ℝ (fun z : E => wChr W (z.ofLp 0) (fX z) (fY z)) y := by
      unfold wChr
      refine DifferentiableAt.add ?_ (DifferentiableAt.fun_sum fun j _ => ?_)
      · refine DifferentiableAt.smul_const (DifferentiableAt.fun_sum fun j _ => ?_) _
        have h0 : DifferentiableAt ℝ (fun z : E => z.ofLp 0) y := (pCLM (m + 1) 0).differentiableAt
        have hw1 : DifferentiableAt ℝ (deriv (W.w j)) u :=
          ((W.smooth j).iterate_deriv 1).differentiable (by simp) u
        have hw0 : DifferentiableAt ℝ (W.w j) u := (W.smooth j).differentiable (by simp) u
        have hjX : DifferentiableAt ℝ (fun z : E => (fX z).ofLp j.succ) y :=
          (pCLM (m + 1) j.succ).differentiableAt.comp y dX
        have hjY : DifferentiableAt ℝ (fun z : E => (fY z).ofLp j.succ) y :=
          (pCLM (m + 1) j.succ).differentiableAt.comp y dY
        exact ((hw1.comp y h0).mul (Real.differentiable_exp.differentiableAt.comp y
          ((hw0.comp y h0).const_mul (-2)))).mul (hjX.mul hjY)
      · refine DifferentiableAt.smul_const ?_ _
        have h0 : DifferentiableAt ℝ (fun z : E => z.ofLp 0) y := (pCLM (m + 1) 0).differentiableAt
        have hw1 : DifferentiableAt ℝ (deriv (W.w j)) u :=
          ((W.smooth j).iterate_deriv 1).differentiable (by simp) u
        have hjX : DifferentiableAt ℝ (fun z : E => (fX z).ofLp j.succ) y :=
          (pCLM (m + 1) j.succ).differentiableAt.comp y dX
        have hjY : DifferentiableAt ℝ (fun z : E => (fY z).ofLp j.succ) y :=
          (pCLM (m + 1) j.succ).differentiableAt.comp y dY
        have hx0 : DifferentiableAt ℝ (fun z : E => (fX z).ofLp 0) y :=
          (pCLM (m + 1) 0).differentiableAt.comp y dX
        have hy0 : DifferentiableAt ℝ (fun z : E => (fY z).ofLp 0) y :=
          (pCLM (m + 1) 0).differentiableAt.comp y dY
        exact (hw1.comp y h0).neg.mul ((hx0.mul hjY).add (hjX.mul hy0))
    have hsymm : fderiv ℝ (fderiv ℝ fY) y ξ η = fderiv ℝ (fderiv ℝ fY) y η ξ :=
      cY2.contDiffAt.isSymmSndFDerivAt (by simp) ξ η
    let br : E := VectorField.mlieBracket (𝓡 (m + 1)) X Y p
    have hbr : br = fderiv ℝ fY y ξ - fderiv ℝ fX y η := warped_mlieBracket_eq W X Y p
    have hrc_expand : (riemannCurvature (m + 1) (warpedCovariantDerivative W) X Y Y p : E) =
        (fderiv ℝ (wVec W (fun q => warpedCovariantDerivative W Y q (Y q))) y ξ +
          wChr W u ξ (fderiv ℝ fY y η + wChr W u η η)) -
        (fderiv ℝ (wVec W (fun q => warpedCovariantDerivative W Y q (X q))) y η +
          wChr W u η (fderiv ℝ fY y ξ + wChr W u ξ η)) -
        (fderiv ℝ fY y br + wChr W u br η) := by
      have ht1 := wCov_ap W (fun q => warpedCovariantDerivative W Y q (Y q)) p (X p)
      have ht2 := wCov_ap W (fun q => warpedCovariantDerivative W Y q (X q)) p (Y p)
      have ht3 := wCov_ap W Y p (VectorField.mlieBracket (𝓡 (m + 1)) X Y p)
      have hs1 := wCov_ap W Y p (Y p)
      have hs2 := wCov_ap W Y p (X p)
      rw [hs1] at ht1; rw [hs2] at ht2; exact congrArg₂ (· - ·) (congrArg₂ (· - ·) ht1 ht2) ht3
    rw [hrc_expand, hYY, hXY, fderiv_fun_add hd1.differentiableAt hdΓY,
      fderiv_fun_add hd2.differentiableAt hdΓX,
      add_apply, add_apply, hd1.fderiv, hd2.fderiv, hchr_fderiv fY dY ξ, hchr_fderiv fX dX η, hbr]
    have hlin1 : wChr W u ξ (fderiv ℝ fY y η + wChr W u η η) = wChr W u ξ (fderiv ℝ fY y η) +
          wChr W u ξ (wChr W u η η) := by
      rw [← wChrC_ap, wChrC_add, add_apply, wChrC_ap, wChrC_ap]
    have hlin2 : wChr W u η (fderiv ℝ fY y ξ + wChr W u ξ η) = wChr W u η (fderiv ℝ fY y ξ) +
          wChr W u η (wChr W u ξ η) := by
      rw [← wChrC_ap, wChrC_add, add_apply, wChrC_ap, wChrC_ap]
    have hlin3 : wChr W u (fderiv ℝ fY y ξ - fderiv ℝ fX y η) η = wChr W u (fderiv ℝ fY y ξ) η -
          wChr W u (fderiv ℝ fX y η) η := by
      rw [← wChrC_ap, map_sub, wChrC_ap, wChrC_ap]
    rw [hlin1, hlin2, hlin3, map_sub, wChr_sym W u η (fderiv ℝ fY y ξ),
      wChr_sym W u ξ (fderiv ℝ fY y η)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    have hfXy : fX y = ξ := rfl
    have hfYy : fY y = η := rfl
    simp only [hfXy, hfYy]; rw [hsymm]
    have hadd_k : ∀ (k : Fin (m + 1)) (a b : Euc (m + 1)),
        (a + b).ofLp k = a.ofLp k + b.ofLp k := fun _ _ _ => rfl
    have hsub_k : ∀ (k : Fin (m + 1)) (a b : Euc (m + 1)),
        (a - b).ofLp k = a.ofLp k - b.ofLp k := fun _ _ _ => rfl
    refine PiLp.ext fun k => ?_
    simp only [wChr_sym W u (fderiv ℝ fY y ξ) η,
      wChr_sym W u (fderiv ℝ fY y η) ξ, hadd_k k, hsub_k k]
    ring
  have hsum_ofLp : ∀ (s : Finset (Fin m)) (f : Fin m → Euc (m + 1)) (k : Fin (m + 1)),
      (∑ j ∈ s, f j).ofLp k = ∑ j ∈ s, (f j).ofLp k := by
    intro s f k
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s has ih =>
      rw [sum_insert has, sum_insert has]; exact congrArg ((f a).ofLp k + ·) ih
  have hdΓ0 : ∀ (du : ℝ) (a : E), (dΓ du a).ofLp 0 =
      du * ∑ i : Fin m, (deriv (deriv (W.w i)) u - 2 * deriv (W.w i) u ^ 2) *
        exp (-2 * W.w i u) * (a.ofLp i.succ * η.ofLp i.succ) := by
    intro du a
    change (_ * (single (0 : Fin (m + 1)) (1 : ℝ)).ofLp 0) +
      (∑ i : Fin m, (du * (-deriv (deriv (W.w i)) u *
        (a.ofLp 0 * η.ofLp i.succ + a.ofLp i.succ * η.ofLp 0))) •
        single i.succ (1 : ℝ)).ofLp 0 = _
    rw [hsum_ofLp, PiLp.single_apply, if_pos rfl, mul_one]
    have hz : ∑ i : Fin m, ((du * (-deriv (deriv (W.w i)) u *
        (a.ofLp 0 * η.ofLp i.succ + a.ofLp i.succ * η.ofLp 0))) •
        (single i.succ (1 : ℝ) : E)).ofLp 0 = 0 := by
      refine sum_eq_zero fun i _ => ?_
      change _ * (single i.succ (1 : ℝ)).ofLp 0 = 0
      rw [PiLp.single_apply, if_neg (Fin.succ_ne_zero i).symm, mul_zero]
    rw [hz, add_zero]
  have hdΓs : ∀ (du : ℝ) (a : E) (i : Fin m), (dΓ du a).ofLp i.succ =
      du * (-deriv (deriv (W.w i)) u * (a.ofLp 0 * η.ofLp i.succ + a.ofLp i.succ * η.ofLp 0)) := by
    intro du a i
    change (_ * (single (0 : Fin (m + 1)) (1 : ℝ)).ofLp i.succ) +
      (∑ j : Fin m, (du * (-deriv (deriv (W.w j)) u *
        (a.ofLp 0 * η.ofLp j.succ + a.ofLp j.succ * η.ofLp 0))) •
        (single j.succ (1 : ℝ) : E)).ofLp i.succ = _
    rw [PiLp.single_apply, if_neg (Fin.succ_ne_zero i), mul_zero, zero_add, hsum_ofLp,
      sum_eq_single i (fun j _ hji => ?_) (fun hi => (hi (Finset.mem_univ i)).elim)]
    · change _ * (single i.succ (1 : ℝ)).ofLp i.succ = _
      rw [PiLp.single_apply, if_pos rfl, mul_one]
    · change _ * (single j.succ (1 : ℝ)).ofLp i.succ = 0
      rw [PiLp.single_apply, if_neg (fun h => hji (Fin.succ_inj.mp h.symm)), mul_zero]
  rw [wInner, hR_alg]
  let Rvec : E := (dΓ (ξ.ofLp 0) η - dΓ (η.ofLp 0) ξ) + (wChr W u ξ (wChr W u η η) -
      wChr W u η (wChr W u ξ η))
  have hR0 : Rvec.ofLp 0 =
      ∑ i : Fin m, (deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * exp (-2 * W.w i u) *
        η.ofLp i.succ * (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) := by
    have heq : Rvec.ofLp 0 = (dΓ (ξ.ofLp 0) η).ofLp 0 - (dΓ (η.ofLp 0) ξ).ofLp 0 +
          ((wChr W u ξ (wChr W u η η)).ofLp 0 - (wChr W u η (wChr W u ξ η)).ofLp 0) := rfl
    rw [heq, hdΓ0, hdΓ0, wChr_0, wChr_0]
    simp only [wChr_s, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hRi : ∀ i : Fin m, Rvec.ofLp i.succ =
      -(deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * η.ofLp 0 *
          (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) -
        ∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u * exp (-2 * W.w j u) *
          η.ofLp j.succ * (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) := by
    intro i
    have heq : Rvec.ofLp i.succ = (dΓ (ξ.ofLp 0) η).ofLp i.succ - (dΓ (η.ofLp 0) ξ).ofLp i.succ +
          ((wChr W u ξ (wChr W u η η)).ofLp i.succ -
            (wChr W u η (wChr W u ξ η)).ofLp i.succ) := rfl
    simp only [heq, hdΓs, wChr_s, wChr_0]
    have hsum_part : -deriv (W.w i) u * (ξ.ofLp i.succ * ∑ j : Fin m, deriv (W.w j) u *
            exp (-2 * W.w j u) * (η.ofLp j.succ * η.ofLp j.succ)) -
        (-deriv (W.w i) u * (η.ofLp i.succ * ∑ j : Fin m, deriv (W.w j) u *
            exp (-2 * W.w j u) * (ξ.ofLp j.succ * η.ofLp j.succ))) =
        -(∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u * exp (-2 * W.w j u) *
            η.ofLp j.succ * (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ)) := by
      simp only [mul_sum, ← Finset.sum_neg_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    linarith
  change Rvec.ofLp 0 * ξ.ofLp 0 +
      ∑ i : Fin m, exp (-2 * W.w i u) * (Rvec.ofLp i.succ * ξ.ofLp i.succ) = _
  rw [hR0]
  simp_rw [hRi]
  have hantisym : ∑ i : Fin m, ∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u *
          exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          (deriv (W.w i) u * deriv (W.w j) u) * exp (-2 * W.w i u) * exp (-2 * W.w j u) *
            (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2 := by
    let term : Fin m → Fin m → ℝ := fun i j => deriv (W.w i) u * deriv (W.w j) u *
        exp (-2 * W.w i u) * exp (-2 * W.w j u) *
        (ξ.ofLp i.succ * η.ofLp j.succ) *
        (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ)
    have hdouble : 2 * (∑ i : Fin m, ∑ j : Fin m, term i j) =
        ∑ i : Fin m, ∑ j : Fin m, (term i j + term j i) := by
      calc 2 * (∑ i : Fin m, ∑ j : Fin m, term i j)
          = (∑ i : Fin m, ∑ j : Fin m, term i j) + ∑ j : Fin m, ∑ i : Fin m, term j i := by
            rw [two_mul]
        _ = (∑ i : Fin m, ∑ j : Fin m, term i j) + ∑ i : Fin m, ∑ j : Fin m, term j i := by
            rw [Finset.sum_comm (f := fun j i => term j i)]
        _ = ∑ i : Fin m, ∑ j : Fin m, (term i j + term j i) := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => sum_add_distrib.symm
    have hpair : ∀ i : Fin m, ∑ j : Fin m, (term i j + term j i) =
        ∑ j ∈ Finset.univ.erase i, (deriv (W.w i) u * deriv (W.w j) u) *
          exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2 := by
      intro i; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : term i i + term i i = 0 := by dsimp [term]; ring
      rw [hdiag, zero_add]
      exact sum_congr rfl fun j _ => by dsimp [term]; ring
    have hsum2 : 2 * (∑ i : Fin m, ∑ j : Fin m, term i j) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (deriv (W.w i) u * deriv (W.w j) u) *
          exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2 := by
      rw [hdouble]; exact sum_congr rfl fun i _ => hpair i
    dsimp only [term] at hsum2; linarith
  have hcombine :
      (∑ i : Fin m, (deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * exp (-2 * W.w i u) *
          η.ofLp i.succ * (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0)) * ξ.ofLp 0 +
        ∑ i : Fin m, exp (-2 * W.w i u) *
          ((-(deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * η.ofLp 0 *
              (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) -
            ∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u * exp (-2 * W.w j u) *
              η.ofLp j.succ * (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ)) *
            ξ.ofLp i.succ) =
      (∑ i : Fin m, (deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * exp (-2 * W.w i u) *
          (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) ^ 2) -
        ∑ i : Fin m, ∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u *
          exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) := by
    have h1 : ∀ i : Fin m, exp (-2 * W.w i u) *
          ((-(deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * η.ofLp 0 *
              (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) -
            ∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u * exp (-2 * W.w j u) *
              η.ofLp j.succ * (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ)) *
            ξ.ofLp i.succ) =
        exp (-2 * W.w i u) * (-(deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) *
          η.ofLp 0 * ξ.ofLp i.succ * (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0)) -
          ∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u *
            exp (-2 * W.w i u) * exp (-2 * W.w j u) *
            (ξ.ofLp i.succ * η.ofLp j.succ) *
            (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) := by
      intro i
      have hsub_mul : (∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u * exp (-2 * W.w j u) *
            η.ofLp j.succ * (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ)) *
          (exp (-2 * W.w i u) * ξ.ofLp i.succ) =
          ∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u *
            exp (-2 * W.w i u) * exp (-2 * W.w j u) *
            (ξ.ofLp i.succ * η.ofLp j.succ) *
            (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) := by
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by ring
      linarith
    simp_rw [h1]
    rw [sum_sub_distrib, sum_mul, ← add_sub_assoc, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [hcombine, hantisym]
lemma warped_planeAreaSq_eq (p : WarpedSpace W) (ξ η : TangentSpace (𝓡 (m + 1)) p) :
    let u : ℝ := p.coords.ofLp 0
    let a : Euc (m + 1) := ξ
    let b : Euc (m + 1) := η
    planeAreaSq ξ η =
      (∑ i : Fin m, exp (-2 * W.w i u) *
        (a.ofLp 0 * b.ofLp i.succ - a.ofLp i.succ * b.ofLp 0) ^ 2) +
        (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          exp (-2 * W.w i u) * exp (-2 * W.w j u) *
            (a.ofLp i.succ * b.ofLp j.succ - a.ofLp j.succ * b.ofLp i.succ) ^ 2 := by
  intro u a b; unfold planeAreaSq; rw [wInner, wInner, wInner]
  change (a.ofLp 0 * a.ofLp 0 + ∑ i : Fin m, exp (-2 * W.w i u) * (a.ofLp i.succ * a.ofLp i.succ)) *
      (b.ofLp 0 * b.ofLp 0 + ∑ i : Fin m, exp (-2 * W.w i u) * (b.ofLp i.succ * b.ofLp i.succ)) -
      (a.ofLp 0 * b.ofLp 0 +
        ∑ i : Fin m, exp (-2 * W.w i u) * (a.ofLp i.succ * b.ofLp i.succ)) ^ 2 = _
  let e : Fin m → ℝ := fun i => exp (-2 * W.w i u)
  have hlag : (∑ i : Fin m, e i * (a.ofLp i.succ * a.ofLp i.succ)) *
        (∑ j : Fin m, e j * (b.ofLp j.succ * b.ofLp j.succ)) -
      (∑ i : Fin m, e i * (a.ofLp i.succ * b.ofLp i.succ)) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        e i * e j * (a.ofLp i.succ * b.ofLp j.succ - a.ofLp j.succ * b.ofLp i.succ) ^ 2 := by
    let t : Fin m → Fin m → ℝ := fun i j => e i * e j * (a.ofLp i.succ ^ 2 * b.ofLp j.succ ^ 2 -
        a.ofLp i.succ * b.ofLp i.succ * a.ofLp j.succ * b.ofLp j.succ)
    have hlhs : (∑ i : Fin m, e i * (a.ofLp i.succ * a.ofLp i.succ)) *
          (∑ j : Fin m, e j * (b.ofLp j.succ * b.ofLp j.succ)) -
        (∑ i : Fin m, e i * (a.ofLp i.succ * b.ofLp i.succ)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, t i j := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by dsimp [t]; ring
    have h2 : 2 * ∑ i : Fin m, ∑ j : Fin m, t i j = ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          e i * e j * (a.ofLp i.succ * b.ofLp j.succ - a.ofLp j.succ * b.ofLp i.succ) ^ 2 := by
      rw [two_mul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : t i i + t i i = 0 := by dsimp [t]; ring
      rw [hdiag, zero_add]
      exact sum_congr rfl fun j _ => by dsimp [t]; ring
    rw [hlhs]; linarith
  have hmix : a.ofLp 0 * a.ofLp 0 * (∑ i : Fin m, e i * (b.ofLp i.succ * b.ofLp i.succ)) +
      (∑ i : Fin m, e i * (a.ofLp i.succ * a.ofLp i.succ)) * (b.ofLp 0 * b.ofLp 0) -
      2 * (a.ofLp 0 * b.ofLp 0) * (∑ i : Fin m, e i * (a.ofLp i.succ * b.ofLp i.succ)) =
      ∑ i : Fin m, e i * (a.ofLp 0 * b.ofLp i.succ - a.ofLp i.succ * b.ofLp 0) ^ 2 := by
    rw [mul_sum, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  dsimp only [e] at hlag hmix; linarith

/-- Two-sided sectional curvature pinching criterion for `WarpedSpace W`. -/
theorem warped_hasPinchedSectionalCurvature {k₁ k₂ : ℝ} (hmix : ∀ (i : Fin m) (u : ℝ),
      k₁ ≤ deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2 ∧
        deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2 ≤ k₂)
    (hhor : ∀ (i j : Fin m), i ≠ j → ∀ u : ℝ, k₁ ≤ -(deriv (W.w i) u * deriv (W.w j) u) ∧
        -(deriv (W.w i) u * deriv (W.w j) u) ≤ k₂) :
    HasPinchedSectionalCurvature (m + 1) (WarpedSpace W) k₁ k₂ := by
  refine ⟨warpedCovariantDerivative W, warpedCovariantDerivative_isLeviCivita W,
    fun X Y hX hY p => ?_⟩
  rw [warped_sectionalCurvature_eq W X Y hX hY p, warped_planeAreaSq_eq W p (X p) (Y p)]
  let u : ℝ := p.coords.ofLp 0
  let ξ : Euc (m + 1) := X p
  let η : Euc (m + 1) := Y p
  have h1_lo : k₁ * ∑ i : Fin m, exp (-2 * W.w i u) *
        (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) ^ 2 ≤
      ∑ i : Fin m, (deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * exp (-2 * W.w i u) *
        (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc]; exact mul_le_r (hmix i u).1 (mul_nonneg (exp_pos _).le (sq_nonneg _))
  have h1_hi : ∑ i : Fin m, (deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * exp (-2 * W.w i u) *
        (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) ^ 2 ≤
      k₂ * ∑ i : Fin m, exp (-2 * W.w i u) *
        (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc]; exact mul_le_r (hmix i u).2 (mul_nonneg (exp_pos _).le (sq_nonneg _))
  have h2_lo : k₁ * ((1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2) ≤
      -((1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        (deriv (W.w i) u * deriv (W.w j) u) * exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2) := by
    rw [← mul_assoc, mul_comm k₁ (1 / 2 : ℝ), mul_assoc, ← mul_neg, mul_sum,
      ← Finset.sum_neg_distrib]
    refine mul_le_l (sum_le_sum fun i _ => ?_) (by norm_num)
    rw [mul_sum, ← Finset.sum_neg_distrib]
    refine sum_le_sum fun j hj => ?_
    have hji : j ≠ i := (mem_erase.mp hj).1
    have hnn : 0 ≤ exp (-2 * W.w i u) * exp (-2 * W.w j u) *
        (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2 :=
      mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (sq_nonneg _)
    have hb := mul_le_r (hhor i j hji.symm u).1 hnn
    linarith
  have h2_hi : -((1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        (deriv (W.w i) u * deriv (W.w j) u) * exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2) ≤
      k₂ * ((1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2) := by
    rw [← mul_assoc, mul_comm k₂ (1 / 2 : ℝ), mul_assoc, ← mul_neg, mul_sum,
      ← Finset.sum_neg_distrib]
    refine mul_le_l (sum_le_sum fun i _ => ?_) (by norm_num)
    rw [mul_sum, ← Finset.sum_neg_distrib]
    refine sum_le_sum fun j hj => ?_
    have hji : j ≠ i := (mem_erase.mp hj).1
    have hnn : 0 ≤ exp (-2 * W.w i u) * exp (-2 * W.w j u) *
        (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2 :=
      mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (sq_nonneg _)
    have hb := mul_le_r (hhor i j hji.symm u).2 hnn
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Cartan-Hadamard theorem for `WarpedSpace W` under the nonpositive curvature condition. -/
theorem warped_isCartanHadamardManifold (hpos : ∀ (i : Fin m) (u : ℝ), 0 ≤ deriv (W.w i) u)
    (hconv : ∀ (i : Fin m) (u : ℝ), deriv (deriv (W.w i)) u ≤ deriv (W.w i) u ^ 2) :
    IsCartanHadamardManifold (m + 1) (WarpedSpace W) := by
  refine ⟨inferInstance, inferInstance, inferInstance,
    ⟨warpedCovariantDerivative W, warpedCovariantDerivative_isLeviCivita W, fun X Y hX hY p => ?_⟩⟩
  rw [warped_sectionalCurvature_eq W X Y hX hY p]
  have h1 : ∑ i : Fin m,
      (deriv (deriv (W.w i)) (p.coords.ofLp 0) - deriv (W.w i) (p.coords.ofLp 0) ^ 2) *
        exp (-2 * W.w i (p.coords.ofLp 0)) *
        ((X p : Euc (m + 1)).ofLp 0 * (Y p : Euc (m + 1)).ofLp i.succ -
          (X p : Euc (m + 1)).ofLp i.succ * (Y p : Euc (m + 1)).ofLp 0) ^ 2 ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hconv i _)) (exp_pos _).le)
      (sq_nonneg _)
  have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
      (deriv (W.w i) (p.coords.ofLp 0) * deriv (W.w j) (p.coords.ofLp 0)) *
        exp (-2 * W.w i (p.coords.ofLp 0)) *
        exp (-2 * W.w j (p.coords.ofLp 0)) *
        ((X p : Euc (m + 1)).ofLp i.succ * (Y p : Euc (m + 1)).ofLp j.succ -
          (X p : Euc (m + 1)).ofLp j.succ * (Y p : Euc (m + 1)).ofLp i.succ) ^ 2 :=
    mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hpos i _) (hpos j _))
        (exp_pos _).le) (exp_pos _).le) (sq_nonneg _))
  linarith

/-- The canonical Riemannian volume measure `exp(-∑_i w_i(u)) du dv` on `WarpedSpace W`. -/
noncomputable def warpedVolume : Measure (WarpedSpace W) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).withDensity fun y =>
    ofReal (exp (-∑ i : Fin m, W.w i (y.ofLp 0)))).map
    (wChart W).symm

/-- `warpedVolume W` satisfies the canonical chart-wise predicate `IsRiemannianVolume`. -/
theorem warpedVolume_isRiemannianVolume :
    IsRiemannianVolume (m + 1) (WarpedSpace W) (warpedVolume W) := by
  intro e he s hs _
  have heq : e = (wChart W).toOpenPartialHomeomorph := he
  subst heq
  let dens : Euc (m + 1) → ℝ≥0∞ := fun y => ofReal (exp (-∑ i : Fin m, W.w i (y.ofLp 0)))
  have hdens_meas : Measurable dens := by
    refine ENNReal.measurable_ofReal.comp (continuous_exp.measurable.comp ?_)
    refine Continuous.measurable (Continuous.neg (continuous_finsetSum _ fun i _ => ?_))
    exact (W.smooth i).continuous.comp (pCLM (m + 1) 0).continuous
  have hme : MeasurableEmbedding (wChart W).symm :=
    (wChart W).symm.isClosedEmbedding.measurableEmbedding
  have hpre : (wChart W).symm ⁻¹' s = (wChart W) '' s := by
    ext y; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hy => ⟨⟨y⟩, hy, rfl⟩, fun ⟨q, hq, hqy⟩ => by rw [← hqy]; cases q; exact hq⟩
  have himg_meas : MeasurableSet ((wChart W) '' s) := by rw [← hpre]; exact hme.measurable hs
  unfold warpedVolume; rw [hme.map_apply, hpre, withDensity_apply _ himg_meas]
  change ∫⁻ y in (wChart W) '' s, dens y = ∫⁻ y in (wChart W) '' s, _
  refine setLIntegral_congr_fun himg_meas fun y _ => ?_
  have hsymm_mf : ∀ k : Fin (m + 1), (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
        (wChart W).toOpenPartialHomeomorph.symm y
        (single k (1 : ℝ)) : Euc (m + 1)) =
      single k (1 : ℝ) :=
    fun k => warped_mfderiv_mk_apply W y (single k (1 : ℝ))
  have hmat : (Matrix.of fun k l : Fin (m + 1) => @inner ℝ (TangentSpace (𝓡 (m + 1))
          ((wChart W).toOpenPartialHomeomorph.symm y)) _
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (wChart W).toOpenPartialHomeomorph.symm y
          (single k (1 : ℝ)))
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (wChart W).toOpenPartialHomeomorph.symm y
          (single l (1 : ℝ)))) =
      Matrix.diagonal (Fin.cases (1 : ℝ) fun i : Fin m => exp (-2 * W.w i (y.ofLp 0))) := by
    ext k l; rw [Matrix.of_apply, wInner, hsymm_mf k, hsymm_mf l]
    change (single k (1 : ℝ)).ofLp 0 * (single l (1 : ℝ)).ofLp 0 +
      ∑ i : Fin m, exp (-2 * W.w i (y.ofLp 0)) * ((single k (1 : ℝ)).ofLp i.succ *
          (single l (1 : ℝ)).ofLp i.succ) = _
    have h0s : ∀ r : Fin m, (0 : Fin (m + 1)) ≠ r.succ := fun r => (Fin.succ_ne_zero r).symm
    refine Fin.cases ?_ (fun i => ?_) k <;> refine Fin.cases ?_ (fun j => ?_) l
    · simp [Fin.succ_ne_zero]
    · simp [Matrix.diagonal_apply_ne, h0s]
    · simp [Matrix.diagonal_apply_ne, Fin.succ_ne_zero, h0s]
    · by_cases hij : i = j
      · subst hij
        simp [PiLp.single_apply, h0s, Fin.succ_inj]
      · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
        rw [Matrix.diagonal_apply_ne _ hne]
        simp only [PiLp.single_apply, h0s, ↓reduceIte, mul_zero, zero_add, Fin.succ_inj]
        refine sum_eq_zero fun r _ => ?_
        by_cases hri : r = i
        · subst hri; simp [hij]
        · simp [hri]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, one_mul, ← Real.exp_sum]
  have hsq : exp (∑ i : Fin m, -2 * W.w i (y.ofLp 0)) =
      (exp (-∑ i : Fin m, W.w i (y.ofLp 0))) ^ 2 := by
    rw [← exp_nat_mul]
    congr 1
    rw [mul_neg, mul_sum, ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hsq, sqrt_sq (exp_pos _).le]
lemma warpedVolume_apply {s : Set (WarpedSpace W)} (hs : MeasurableSet s) :
    warpedVolume W s = ∫⁻ y in WarpedSpace.coords '' s,
      ofReal (exp (-∑ i : Fin m, W.w i (y.ofLp 0))) := by
  have hme : MeasurableEmbedding (wChart W).symm :=
    (wChart W).symm.isClosedEmbedding.measurableEmbedding
  have hpre : (wChart W).symm ⁻¹' s = WarpedSpace.coords '' s := by
    ext y
    exact ⟨fun hy => ⟨⟨y⟩, hy, rfl⟩, fun ⟨q, hq, hqy⟩ => by rw [← hqy]; cases q; exact hq⟩
  have hmeas : MeasurableSet (WarpedSpace.coords '' s) := by rw [← hpre]; exact hme.measurable hs
  unfold warpedVolume; rw [hme.map_apply, hpre, withDensity_apply _ hmeas]

/-! ### Section 3B: Busemann distance estimates, horospherical lattices, and ball-volume bounds -/

/-- Build a point of `WarpedSpace W` from its vertical coordinate `u : ℝ` and horizontal fiber
coordinates `v : Fin m → ℝ`. -/
noncomputable def wMk (u : ℝ) (v : Fin m → ℝ) : WarpedSpace W :=
  ⟨WithLp.toLp 2 (Fin.cases u v)⟩
@[simp] lemma warpedMk_zero (u : ℝ) (v : Fin m → ℝ) : (wMk W u v).coords.ofLp 0 = u := rfl
@[simp] lemma warpedMk_succ (u : ℝ) (v : Fin m → ℝ) (i : Fin m) :
    (wMk W u v).coords.ofLp i.succ = v i := rfl
lemma warpedMk_eta (p : WarpedSpace W) :
    wMk W (p.coords.ofLp 0) (fun i => p.coords.ofLp i.succ) = p := by
  cases p with
  | mk y =>
    exact congrArg WarpedSpace.mk (PiLp.ext fun k => Fin.cases rfl (fun _ => rfl) k)
lemma warped_dist_le_vertical (u₀ u₁ : ℝ) (v : Fin m → ℝ) :
    dist (wMk W u₀ v) (wMk W u₁ v) ≤ |u₁ - u₀| := by
  let p₀ : Euc (m + 1) := (wMk W u₀ v).coords
  let p₁ : Euc (m + 1) := (wMk W u₁ v).coords
  let c : ℝ → Euc (m + 1) := fun t => p₀ + t • (p₁ - p₀)
  have hc : ContDiff ℝ 1 c := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hderiv : ∀ t : ℝ, deriv c t = p₁ - p₀ := fun t => by
    have hd : HasDerivAt c ((1 : ℝ) • (p₁ - p₀)) t :=
      ((hasDerivAt_id t).smul_const (p₁ - p₀)).const_add p₀
    rw [one_smul] at hd; exact hd.deriv
  have hc0 : c 0 = (wMk W u₀ v).coords := by simp [c, p₀]
  have hc1 : c 1 = (wMk W u₁ v).coords := by simp [c, p₀, p₁]
  have hle := wDist_int W (zero_le_one' ℝ) hc hc0 hc1
  refine hle.trans ?_
  have hint_eq : ∀ t : ℝ, sqrt
      ((deriv c t).ofLp 0 ^ 2 + ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) *
        (deriv c t).ofLp i.succ ^ 2) = |u₁ - u₀| := fun t => by
    rw [hderiv t]
    have h0 : (p₁ - p₀).ofLp 0 = u₁ - u₀ := rfl
    have hs : ∀ i : Fin m, (p₁ - p₀).ofLp i.succ = 0 := fun i => sub_self (v i)
    simp only [h0, hs, zero_pow two_ne_zero, mul_zero,
      Finset.sum_const_zero, add_zero, sqrt_sq_eq_abs]
  have hint_const : ∫ _t in Icc (0 : ℝ) 1, |u₁ - u₀| = |u₁ - u₀| := by
    rw [setIntegral_const, smul_eq_mul, volume_real_Icc_of_le (zero_le_one' ℝ), sub_zero, one_mul]
  exact (setIntegral_congr_fun measurableSet_Icc fun t _ => hint_eq t).trans hint_const |>.le
lemma warped_dist_le_horizontal (U : ℝ) (v₀ v₁ : Fin m → ℝ) :
    dist (wMk W U v₀) (wMk W U v₁) ≤
      sqrt (∑ i : Fin m, exp (-2 * W.w i U) * (v₁ i - v₀ i) ^ 2) := by
  let p₀ : Euc (m + 1) := (wMk W U v₀).coords
  let p₁ : Euc (m + 1) := (wMk W U v₁).coords
  let c : ℝ → Euc (m + 1) := fun t => p₀ + t • (p₁ - p₀)
  have hc : ContDiff ℝ 1 c := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hderiv : ∀ t : ℝ, deriv c t = p₁ - p₀ := fun t => by
    have hd : HasDerivAt c ((1 : ℝ) • (p₁ - p₀)) t :=
      ((hasDerivAt_id t).smul_const (p₁ - p₀)).const_add p₀
    rw [one_smul] at hd; exact hd.deriv
  have hc0 : c 0 = (wMk W U v₀).coords := by simp [c, p₀]
  have hc1 : c 1 = (wMk W U v₁).coords := by simp [c, p₀, p₁]
  refine (wDist_int W (zero_le_one' ℝ) hc hc0 hc1).trans ?_
  have hint_eq : ∀ t : ℝ, sqrt
      ((deriv c t).ofLp 0 ^ 2 + ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) *
        (deriv c t).ofLp i.succ ^ 2) =
      sqrt (∑ i : Fin m, exp (-2 * W.w i U) * (v₁ i - v₀ i) ^ 2) := fun t => by
    rw [hderiv t]
    have h0 : (p₁ - p₀).ofLp 0 = 0 := sub_self U
    have hct0 : (c t).ofLp 0 = U := by change U + t * (U - U) = U; ring
    have hs : ∀ i : Fin m, (p₁ - p₀).ofLp i.succ = v₁ i - v₀ i := fun _ => rfl
    simp only [h0, hct0, hs, zero_pow two_ne_zero, zero_add]
  have hint_const : ∫ _t in Icc (0 : ℝ) 1,
      sqrt (∑ i : Fin m, exp (-2 * W.w i U) * (v₁ i - v₀ i) ^ 2) =
      sqrt (∑ i : Fin m, exp (-2 * W.w i U) * (v₁ i - v₀ i) ^ 2) := by
    rw [setIntegral_const, smul_eq_mul, volume_real_Icc_of_le (zero_le_one' ℝ), sub_zero, one_mul]
  exact ((setIntegral_congr_fun measurableSet_Icc fun t _ => hint_eq t).trans hint_const).le
lemma wBridge (p q : WarpedSpace W) {U : ℝ}
    (hpU : p.coords.ofLp 0 ≤ U) (hqU : q.coords.ofLp 0 ≤ U) :
    dist p q ≤ (2 * U - p.coords.ofLp 0 - q.coords.ofLp 0) +
      sqrt (∑ i : Fin m, exp (-2 * W.w i U) *
        (q.coords.ofLp i.succ - p.coords.ofLp i.succ) ^ 2) := by
  let vp : Fin m → ℝ := fun i => p.coords.ofLp i.succ
  let vq : Fin m → ℝ := fun i => q.coords.ofLp i.succ
  have htri : dist p q ≤ dist p (wMk W U vp) +
      dist (wMk W U vp) (wMk W U vq) + dist (wMk W U vq) q :=
    (dist_triangle4 p (wMk W U vp) (wMk W U vq) q)
  have h1 : dist p (wMk W U vp) ≤ U - p.coords.ofLp 0 := by
    conv_lhs => rw [← warpedMk_eta W p]
    exact (warped_dist_le_vertical W _ U vp).trans_eq (abs_of_nonneg (sub_nonneg.mpr hpU))
  have h2 : dist (wMk W U vp) (wMk W U vq) ≤
      sqrt (∑ i : Fin m, exp (-2 * W.w i U) * (vq i - vp i) ^ 2) :=
    warped_dist_le_horizontal W U vp vq
  have h3 : dist (wMk W U vq) q ≤ U - q.coords.ofLp 0 := by
    rw [dist_comm]
    conv_lhs => rw [← warpedMk_eta W q]
    exact (warped_dist_le_vertical W _ U vq).trans_eq (abs_of_nonneg (sub_nonneg.mpr hqU))
  linarith

/-- Explicit constant controlling horizontal layer integrals on `WarpedSpace W`. -/
noncomputable def layerConst (b : ℝ) : ℝ := (2 / b + 2) / (1 - exp (-b)) + 2 / (1 - exp (-b)) ^ 2
lemma lC_pos {b : ℝ} (hb : 0 < b) : 0 < layerConst b := by
  have h1 : 0 < 1 - exp (-b) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  unfold layerConst; positivity
lemma wSub_ge {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {b : ℝ}
    (hb : ∀ t, b ≤ deriv f t) {u v : ℝ} (huv : u ≤ v) :
    b * (v - u) ≤ f v - f u := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  exact Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc u v)
    hdiff.continuous.continuousOn hdiff.differentiableOn
    (fun t _ => hb t) u (left_mem_Icc.mpr huv) v (right_mem_Icc.mpr huv) huv
lemma wSub_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ}
    (ha : ∀ t, deriv f t ≤ a) {u v : ℝ} (huv : u ≤ v) :
    f v - f u ≤ a * (v - u) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  exact Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc u v)
    hdiff.continuous.continuousOn hdiff.differentiableOn
    (fun t _ => ha t) u (left_mem_Icc.mpr huv) v (right_mem_Icc.mpr huv) huv
private lemma geom_ag {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑ k ∈ Finset.range K, r ^ k ≤ 1 / (1 - r)) ∧
      (∑ k ∈ Finset.range K, (k : ℝ) * r ^ k ≤ 1 / (1 - r) ^ 2) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hg : ∑ k ∈ Finset.range K, r ^ k ≤ 1 / (1 - r) := by
    have hmul : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
      rw [div_eq_div_iff (sub_ne_zero.mpr hr1.ne) h1mr.ne']; ring
    rw [geom_sum_eq hr1.ne, hmul]; exact div_le_r (sub_le_self 1 (pow_nonneg hr0 K)) h1mr.le
  refine ⟨hg, ?_⟩
  have htele : ∀ n : ℕ,
      (1 - r) * ∑ k ∈ Finset.range n, (k : ℝ) * r ^ k ≤ ∑ k ∈ Finset.range n, r ^ k := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      have haux : (1 - r) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * r ^ k +
          (n : ℝ) * r ^ (n + 1) = ∑ k ∈ Finset.range n, r ^ (k + 1) := by
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [sum_range_succ, sum_range_succ (fun k => r ^ (k + 1)), mul_add]; push_cast at ihm ⊢
          linarith [show (1 - r) * (((m : ℝ) + 1) * r ^ (m + 1)) +
              ((m : ℝ) + 1) * r ^ (m + 2) - (m : ℝ) * r ^ (m + 1) = r ^ (m + 1) by ring]
      have hnn : 0 ≤ (n : ℝ) * r ^ (n + 1) := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 _)
      have hsub : ∑ k ∈ Finset.range n, r ^ (k + 1) ≤ ∑ k ∈ Finset.range (n + 1), r ^ k := by
        rw [Finset.sum_range_succ' (fun k => r ^ k) n]
        linarith [show (0 : ℝ) ≤ r ^ 0 by simp]
      linarith
  have h2 : (1 - r) * ∑ k ∈ Finset.range K, (k : ℝ) * r ^ k ≤ 1 / (1 - r) := (htele K).trans hg
  rw [le_div_iff₀ (sq_pos_of_pos h1mr)]
  calc (∑ k ∈ Finset.range K, (k : ℝ) * r ^ k) * (1 - r) ^ 2
      = ((1 - r) * ∑ k ∈ Finset.range K, (k : ℝ) * r ^ k) * (1 - r) := by ring
    _ ≤ (1 / (1 - r)) * (1 - r) := mul_le_r h2 h1mr.le
    _ = 1 := one_div_mul_cancel h1mr.ne'
private lemma coord_sub_le_setIntegral_Icc {c : ℝ → Euc (m + 1)}
    (hc : ContDiffOn ℝ 1 c (Icc 0 1)) (k : Fin (m + 1)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    |(c t).ofLp k - (c s).ofLp k| ≤ ∫ τ in Icc s t, |(derivWithin c (Icc 0 1) τ).ofLp k| := by
  by_cases heq : s = t
  · subst heq; simp [Measure.restrict_singleton]
  have hlt : s < t := lt_of_le_of_ne hst heq
  let g : ℝ → ℝ := fun τ => (c τ).ofLp k
  let g' : ℝ → ℝ := fun τ => (derivWithin c (Icc 0 1) τ).ofLp k
  have hg_cont : ContinuousOn g (Icc s t) :=
    ((pCLM (m + 1) k).continuous.comp_continuousOn hc.continuousOn).mono (Icc_subset_Icc hs ht)
  have hg'_cont : ContinuousOn g' (Icc 0 1) := (pCLM (m + 1) k).continuous.comp_continuousOn
      (hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  have hg_hd : ∀ τ ∈ Ioo s t, HasDerivAt g (g' τ) τ := fun τ hτ => by
    have h0 : 0 < τ := lt_of_le_of_lt hs hτ.1
    have h1 : τ < 1 := lt_of_lt_of_le hτ.2 ht
    have hcd : DifferentiableAt ℝ c τ :=
      (hc.differentiableOn one_ne_zero τ ⟨h0.le, h1.le⟩).differentiableAt (Icc_mem_nhds h0 h1)
    have hdw : deriv c τ = derivWithin c (Icc 0 1) τ :=
      (hcd.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one τ ⟨h0.le, h1.le⟩)).symm
    have hcomp := (pCLM (m + 1) k).hasFDerivAt.comp_hasDerivAt τ hcd.hasDerivAt
    have hval : (pCLM (m + 1) k) (deriv c τ) = g' τ := by rw [hdw]; rfl
    exact hval ▸ hcomp
  have hg'_int : IntervalIntegrable g' volume s t :=
    (hg'_cont.mono (Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc hst
  have hftc : ∫ τ in s..t, g' τ = g t - g s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hg_cont hg_hd hg'_int
  rw [← hftc, intervalIntegral.integral_of_le hst, restrict_Ioc_eq_restrict_Icc]
  exact norm_integral_le_integral_norm g'
lemma wCoord_le {b : ℝ} (hb : 0 < b) (hwb : ∀ (i : Fin m) (u : ℝ), b ≤ deriv (W.w i) u)
    (p q : WarpedSpace W) (i : Fin m) :
    |q.coords.ofLp i.succ - p.coords.ofLp i.succ| ≤
      layerConst b * exp (W.w i ((dist p q + p.coords.ofLp 0 + q.coords.ofLp 0) / 2)) := by
  let u₀ : ℝ := p.coords.ofLp 0
  let u₁ : ℝ := q.coords.ofLp 0
  have hfor_lt : ∀ ρ : ℝ, dist p q < ρ →
      |q.coords.ofLp i.succ - p.coords.ofLp i.succ| ≤
        layerConst b * exp (W.w i ((ρ + u₀ + u₁) / 2)) := by
    intro ρ hρ
    obtain ⟨c, hc, hc0, hc1, hlen⟩ := wCurve_lt W hρ
    let u : ℝ → ℝ := fun t => (c t).ofLp 0
    let spd : ℝ → ℝ := fun t => sqrt ((derivWithin c (Icc 0 1) t).ofLp 0 ^ 2 +
        ∑ j : Fin m, exp (-2 * W.w j (u t)) * (derivWithin c (Icc 0 1) t).ofLp j.succ ^ 2)
    have hu_cont : ContinuousOn u (Icc 0 1) :=
      (pCLM (m + 1) 0).continuous.comp_continuousOn hc.continuousOn
    have hspd_nn : ∀ t, 0 ≤ spd t := fun _ => sqrt_nonneg _
    have hspd_cont : ContinuousOn spd (Icc 0 1) := by
      have hdc := hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
      refine continuous_sqrt.comp_continuousOn
        (ContinuousOn.add ?_ (continuousOn_finsetSum _ fun j _ => ?_))
      · exact ((pCLM (m + 1) 0).continuous.comp_continuousOn hdc).pow 2
      · exact (continuous_exp.comp_continuousOn (continuousOn_const.mul
          ((W.smooth j).continuous.comp_continuousOn hu_cont))).mul
          (((pCLM (m + 1) j.succ).continuous.comp_continuousOn hdc).pow 2)
    have hspd_int : IntegrableOn spd (Icc 0 1) := hspd_cont.integrableOn_compact isCompact_Icc
    have hu0_spd : ∀ t, |(derivWithin c (Icc 0 1) t).ofLp 0| ≤ spd t := fun t => by
      rw [← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (le_add_of_nonneg_right
        (sum_nonneg fun j _ => mul_nonneg (exp_pos _).le (sq_nonneg _)))
    have hvi_spd : ∀ t, |(derivWithin c (Icc 0 1) t).ofLp i.succ| ≤
        exp (W.w i (u t)) * spd t := fun t => by
      have hterm : exp (-2 * W.w i (u t)) * (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2 ≤
          spd t ^ 2 := by
        have hsq : spd t ^ 2 = (derivWithin c (Icc 0 1) t).ofLp 0 ^ 2 +
            ∑ j : Fin m, exp (-2 * W.w j (u t)) * (derivWithin c (Icc 0 1) t).ofLp j.succ ^ 2 :=
          sq_sqrt (add_nonneg (sq_nonneg _)
            (sum_nonneg fun j _ => mul_nonneg (exp_pos _).le (sq_nonneg _)))
        rw [hsq]
        have hsing : exp (-2 * W.w i (u t)) * (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2 ≤
            ∑ j : Fin m, exp (-2 * W.w j (u t)) * (derivWithin c (Icc 0 1) t).ofLp j.succ ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin m => exp (-2 * W.w j (u t)) *
              (derivWithin c (Icc 0 1) t).ofLp j.succ ^ 2)
            (fun j _ => mul_nonneg (exp_pos _).le (sq_nonneg _)) (Finset.mem_univ i)
        exact le_add_of_nonneg_of_le (sq_nonneg _) hsing
      have hmul : (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2 ≤
          (exp (W.w i (u t)) * spd t) ^ 2 := by
        calc (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2
            = exp (2 * W.w i (u t)) *
                (exp (-2 * W.w i (u t)) * (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2) := by
              rw [← mul_assoc, ← exp_add]
              have hz : 2 * W.w i (u t) + -2 * W.w i (u t) = 0 := by ring
              rw [hz, exp_zero, one_mul]
          _ ≤ exp (2 * W.w i (u t)) * spd t ^ 2 :=
              mul_le_l hterm (exp_pos _).le
          _ = (exp (W.w i (u t)) * spd t) ^ 2 := by
              rw [mul_pow, ← exp_nat_mul]; push_cast; ring
      rw [← sqrt_sq_eq_abs]
      exact (sqrt_le_sqrt hmul).trans_eq (sqrt_sq (mul_nonneg (exp_pos _).le (hspd_nn t)))
    have hsplit3 : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ 1 →
        (u s - u₀) + (∫ τ in Icc s t, spd τ) + (u t - u₁) ≤ ρ := by
      intro s t hs hst ht
      have h1 : u s - u₀ ≤ ∫ τ in Icc 0 s, spd τ := by
        have huc0 : u 0 = u₀ := congrArg (fun z => z.ofLp 0) hc0
        calc u s - u₀ = u s - u 0 := by rw [huc0]
          _ ≤ |u s - u 0| := le_abs_self _
          _ ≤ ∫ τ in Icc 0 s, |(derivWithin c (Icc 0 1) τ).ofLp 0| :=
              coord_sub_le_setIntegral_Icc hc 0 le_rfl hs (hst.trans ht)
          _ ≤ ∫ τ in Icc 0 s, spd τ := setIntegral_mono_on
              (((pCLM (m + 1) 0).continuous.comp_continuousOn
                (hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).norm.mono
                (Icc_subset_Icc le_rfl (hst.trans ht)) |>.integrableOn_compact isCompact_Icc)
              (hspd_int.mono_set (Icc_subset_Icc le_rfl (hst.trans ht)))
              measurableSet_Icc (fun τ _ => hu0_spd τ)
      have h3 : u t - u₁ ≤ ∫ τ in Icc t 1, spd τ := by
        have huc1 : u 1 = u₁ := congrArg (fun z => z.ofLp 0) hc1
        calc u t - u₁ = -(u 1 - u t) := by rw [huc1]; ring
          _ ≤ |u 1 - u t| := neg_le_abs _
          _ ≤ ∫ τ in Icc t 1, |(derivWithin c (Icc 0 1) τ).ofLp 0| :=
              coord_sub_le_setIntegral_Icc hc 0 (hs.trans hst) ht le_rfl
          _ ≤ ∫ τ in Icc t 1, spd τ := setIntegral_mono_on
              (((pCLM (m + 1) 0).continuous.comp_continuousOn
                (hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).norm.mono
                (Icc_subset_Icc (hs.trans hst) le_rfl) |>.integrableOn_compact isCompact_Icc)
              (hspd_int.mono_set (Icc_subset_Icc (hs.trans hst) le_rfl))
              measurableSet_Icc (fun τ _ => hu0_spd τ)
      have hsum : (∫ τ in Icc 0 s, spd τ) + (∫ τ in Icc s t, spd τ) +
          (∫ τ in Icc t 1, spd τ) = ∫ τ in Icc (0 : ℝ) 1, spd τ := by
        simp only [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hs,
          ← intervalIntegral.integral_of_le hst, ← intervalIntegral.integral_of_le ht,
          ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
        have hi1 : IntervalIntegrable spd volume 0 s :=
          (hspd_cont.mono (Icc_subset_Icc le_rfl (hst.trans ht))).intervalIntegrable_of_Icc hs
        have hi2 : IntervalIntegrable spd volume s t :=
          (hspd_cont.mono (Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc hst
        have hi3 : IntervalIntegrable spd volume t 1 :=
          (hspd_cont.mono (Icc_subset_Icc (hs.trans hst) le_rfl)).intervalIntegrable_of_Icc ht
        rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
          intervalIntegral.integral_add_adjacent_intervals
            ((hspd_cont.mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc (hs.trans hst))
            hi3]
      have hlen' : ∫ τ in Icc (0 : ℝ) 1, spd τ < ρ := hlen
      have hle1 : u s - u₀ + ∫ τ in Icc s t, spd τ ≤
          (∫ τ in Icc 0 s, spd τ) + ∫ τ in Icc s t, spd τ :=
        add_le_add h1 (le_refl _)
      exact (add_le_add hle1 h3).trans (hsum.trans_lt hlen').le
    obtain ⟨tM, htM, hUM⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (zero_le_one' ℝ)) hu_cont
    obtain ⟨tm, htm, hUm⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (zero_le_one' ℝ)) hu_cont
    let U : ℝ := u tM
    have hU_ge : ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ U := fun t ht => hUM ht
    have hUm_le : ∀ t ∈ Icc (0 : ℝ) 1, u tm ≤ u t := fun t ht => hUm ht
    have h2U : 2 * U - u₀ - u₁ ≤ ρ := by
      have h : (U - u₀) + (∫ τ in Icc tM tM, spd τ) + (U - u₁) ≤ ρ := hsplit3 htM.1 le_rfl htM.2
      have h0 : ∫ τ in Icc tM tM, spd τ = 0 := by simp [Measure.restrict_singleton]
      linarith
    let δ : ℝ := (ρ + u₀ + u₁) / 2 - U
    have hδ_nn : 0 ≤ δ := by dsimp [δ]; linarith
    let uR : Icc (0 : ℝ) 1 → ℝ := fun x => u x.1
    have huR_cont : Continuous uR := hu_cont.comp_continuous continuous_subtype_val fun x => x.2
    let S : ℕ → Set ℝ := fun k => {t ∈ Icc (0 : ℝ) 1 | U - (k : ℝ) - 1 < u t ∧ u t ≤ U - (k : ℝ)}
    have hS_meas : ∀ k, MeasurableSet (S k) := fun k => by
      have hpre : ((↑) : Icc (0 : ℝ) 1 → ℝ) ''
          (uR ⁻¹' Ioc (U - (k : ℝ) - 1) (U - (k : ℝ))) = S k := by
        ext t
        exact ⟨fun ⟨a, h1, h2⟩ => by subst h2; exact ⟨a.2, h1⟩,
          fun ⟨ht, h1⟩ => ⟨⟨t, ht⟩, h1, rfl⟩⟩
      rw [← hpre]
      exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
        (huR_cont.measurable measurableSet_Ioc)
    have hS_budget : ∀ k : ℕ, ∫ τ in S k, spd τ ≤ 2 * δ + 2 * (k : ℝ) + 2 := fun k => by
      let E : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | U - (k : ℝ) - 1 ≤ u t}
      have hE_ne : E.Nonempty := ⟨tM, htM, by dsimp [U]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩
      have hE_closed : IsClosed E := by
        have heq : E = ((↑) : Icc (0 : ℝ) 1 → ℝ) '' (uR ⁻¹' Ici (U - (k : ℝ) - 1)) := by
          ext t
          exact ⟨fun ⟨ht, h⟩ => ⟨⟨t, ht⟩, h, rfl⟩, fun ⟨a, h, he⟩ => by subst he; exact ⟨a.2, h⟩⟩
        rw [heq]
        have hcomp : IsCompact (uR ⁻¹' Ici (U - (k : ℝ) - 1)) :=
          (isCompact_iff_compactSpace.mp isCompact_Icc).isCompact_univ.of_isClosed_subset
            (isClosed_Ici.preimage huR_cont) (Set.subset_univ _)
        exact (hcomp.image continuous_subtype_val).isClosed
      have hE_bddB : BddBelow E := ⟨0, fun t ht => ht.1.1⟩
      have hE_bddA : BddAbove E := ⟨1, fun t ht => ht.1.2⟩
      let ak : ℝ := sInf E
      let bk : ℝ := sSup E
      have hak : ak ∈ E := hE_closed.csInf_mem hE_ne hE_bddB
      have hbk : bk ∈ E := hE_closed.csSup_mem hE_ne hE_bddA
      have hab : ak ≤ bk := csInf_le hE_bddB hbk
      have hsub : S k ⊆ Icc ak bk := fun t ht =>
        ⟨csInf_le hE_bddB ⟨ht.1, ht.2.1.le⟩, le_csSup hE_bddA ⟨ht.1, ht.2.1.le⟩⟩
      have hmono : ∫ τ in S k, spd τ ≤ ∫ τ in Icc ak bk, spd τ :=
        setIntegral_mono_set (hspd_int.mono_set (Icc_subset_Icc hak.1.1 hbk.1.2))
          (Eventually.of_forall hspd_nn) hsub.eventuallyLE
      have hsp : (u ak - u₀) + (∫ τ in Icc ak bk, spd τ) + (u bk - u₁) ≤ ρ :=
        hsplit3 hak.1.1 hab hbk.1.2
      have haku : U - (k : ℝ) - 1 ≤ u ak := hak.2
      have hbku : U - (k : ℝ) - 1 ≤ u bk := hbk.2
      have hbud : ∫ τ in Icc ak bk, spd τ ≤ 2 * δ + 2 * (k : ℝ) + 2 := by
        calc ∫ τ in Icc ak bk, spd τ
            ≤ ρ - (u ak - u₀) - (u bk - u₁) := by linarith
          _ ≤ ρ - (U - (k : ℝ) - 1 - u₀) - (U - (k : ℝ) - 1 - u₁) := by linarith
          _ = 2 * δ + 2 * (k : ℝ) + 2 := by dsimp [δ]; ring
      exact hmono.trans hbud
    let K : ℕ := Nat.floor (U - u tm) + 1
    have hS_disj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂) := fun k₁ k₂ hne =>
      Set.disjoint_left.mpr fun t ht1 ht2 => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [ht1.2.1, ht2.2.2]
        · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [ht2.2.1, ht1.2.2]
    have hS_union : (⋃ k ∈ Finset.range K, S k) = Icc (0 : ℝ) 1 := by
      ext t; simp only [Set.mem_iUnion, Finset.mem_range]
      refine ⟨fun ⟨k, _, htk⟩ => htk.1, fun ht => ?_⟩
      let k : ℕ := Nat.floor (U - u t)
      have hnn : 0 ≤ U - u t := sub_nonneg.mpr (hU_ge t ht)
      have hk1 : (k : ℝ) ≤ U - u t := floor_le hnn
      have hk2 : U - u t < (k : ℝ) + 1 := lt_floor_add_one (U - u t)
      have hkK : k < K := lt_succ_of_le (Nat.floor_mono (sub_le_sub_left (hUm_le t ht) U))
      exact ⟨k, hkK, ht, by linarith, by linarith⟩
    let vi' : ℝ → ℝ := fun t => |(derivWithin c (Icc 0 1) t).ofLp i.succ|
    have hvi'_int : IntegrableOn vi' (Icc 0 1) :=
      (((pCLM (m + 1) i.succ).continuous.comp_continuousOn
        (hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).norm
        |>.integrableOn_compact isCompact_Icc)
    have hstep1 : |q.coords.ofLp i.succ - p.coords.ofLp i.succ| ≤
        ∑ k ∈ Finset.range K, ∫ t in S k, vi' t := by
      have h01 := coord_sub_le_setIntegral_Icc hc i.succ le_rfl (zero_le_one' ℝ) le_rfl
      rw [hc0, hc1] at h01
      refine h01.trans_eq ?_
      change ∫ t in Icc (0 : ℝ) 1, vi' t = _
      rw [← hS_union, integral_biUnion_finset (Finset.range K) (fun k _ => hS_meas k)
        (fun k₁ _ k₂ _ hne => hS_disj k₁ k₂ hne)
        (fun k _ => hvi'_int.mono_set (fun t ht => ht.1))]
    have hslice : ∀ k ∈ Finset.range K, ∫ t in S k, vi' t ≤
        exp (W.w i U) * ((2 * δ + 2 * (k : ℝ) + 2) * (exp (-b)) ^ k) := by
      intro k _
      have hpt : ∀ t ∈ S k, vi' t ≤ exp (W.w i U - b * (k : ℝ)) * spd t := fun t ht => by
        have hwle : W.w i (u t) ≤ W.w i U - b * (k : ℝ) := by
          have h1 := wSub_ge (W.smooth i) (hwb i) (hU_ge t ht.1)
          have h2 : (k : ℝ) ≤ U - u t := by linarith [ht.2.2]
          have h3 : b * (k : ℝ) ≤ b * (U - u t) := mul_le_l h2 hb.le
          linarith
        exact (hvi_spd t).trans (mul_le_r (exp_le_exp.mpr hwle) (hspd_nn t))
      have hint : ∫ t in S k, vi' t ≤ exp (W.w i U - b * (k : ℝ)) * ∫ t in S k, spd t := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hvi'_int.mono_set fun t ht => ht.1)
          ((hspd_int.mono_set fun t ht => ht.1).const_mul _) (hS_meas k) hpt
      have hpow : exp (W.w i U - b * (k : ℝ)) = exp (W.w i U) * (exp (-b)) ^ k := by
        rw [sub_eq_add_neg, exp_add, ← exp_nat_mul]
        congr 2; ring
      calc ∫ t in S k, vi' t
          ≤ exp (W.w i U - b * (k : ℝ)) * ∫ t in S k, spd t := hint
        _ ≤ exp (W.w i U - b * (k : ℝ)) * (2 * δ + 2 * (k : ℝ) + 2) :=
            mul_le_l (hS_budget k) (exp_pos _).le
        _ = exp (W.w i U) * ((2 * δ + 2 * (k : ℝ) + 2) * (exp (-b)) ^ k) := by
            rw [hpow]; ring
    have hwU : exp (W.w i U) ≤ exp (W.w i ((ρ + u₀ + u₁) / 2)) * exp (-b * δ) := by
      have hle : U ≤ (ρ + u₀ + u₁) / 2 := by dsimp [δ] at hδ_nn; linarith
      have hm := wSub_ge (W.smooth i) (hwb i) hle
      have hsub : b * ((ρ + u₀ + u₁) / 2 - U) = b * δ := rfl
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    let r : ℝ := exp (-b)
    have hr0 : 0 ≤ r := (exp_pos _).le
    have hr1 : r < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
    obtain ⟨hgeom, harith⟩ := geom_ag hr0 hr1 K
    have hsum_split : ∑ k ∈ Finset.range K, (2 * δ + 2 * (k : ℝ) + 2) * r ^ k =
        (2 * δ + 2) * (∑ k ∈ Finset.range K, r ^ k) +
          2 * (∑ k ∈ Finset.range K, (k : ℝ) * r ^ k) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    have hsum_le : ∑ k ∈ Finset.range K, (2 * δ + 2 * (k : ℝ) + 2) * r ^ k ≤
        (2 * δ + 2) * (1 / (1 - r)) + 2 * (1 / (1 - r) ^ 2) := by
      rw [hsum_split]
      exact add_le_add (mul_le_l hgeom (by positivity))
        (mul_le_l harith zero_le_two)
    have hδ_exp : exp (-b * δ) * (2 * δ + 2) ≤ 2 / b + 2 := by
      have h1 : δ * exp (-b * δ) ≤ 1 / b := by
        rw [le_div_iff₀ hb]
        have hpos : 0 < exp (b * δ) := exp_pos _
        have hle : b * δ ≤ exp (b * δ) :=
          (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (b * δ))
        calc δ * exp (-b * δ) * b
            = (b * δ) * exp (-(b * δ)) := by ring
          _ ≤ exp (b * δ) * exp (-(b * δ)) :=
              mul_le_r hle (exp_pos _).le
          _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      have h2 : exp (-b * δ) ≤ 1 :=
        exp_le_one_iff.mpr (by nlinarith)
      calc exp (-b * δ) * (2 * δ + 2)
          = 2 * (δ * exp (-b * δ)) + 2 * exp (-b * δ) := by ring
        _ ≤ 2 * (1 / b) + 2 * 1 := add_le_add
            (mul_le_l h1 zero_le_two) (mul_le_l h2 zero_le_two)
        _ = 2 / b + 2 := by ring
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have hcoeff : exp (-b * δ) *
        ((2 * δ + 2) * (1 / (1 - r)) + 2 * (1 / (1 - r) ^ 2)) ≤ layerConst b := by
      have h2 : exp (-b * δ) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
      have ha1 : exp (-b * δ) * ((2 * δ + 2) * (1 / (1 - r))) ≤ (2 / b + 2) / (1 - r) := by
        calc exp (-b * δ) * ((2 * δ + 2) * (1 / (1 - r)))
            = (exp (-b * δ) * (2 * δ + 2)) / (1 - r) := by ring
          _ ≤ (2 / b + 2) / (1 - r) := div_le_r hδ_exp h1mr.le
      have ha2 : exp (-b * δ) * (2 * (1 / (1 - r) ^ 2)) ≤ 2 / (1 - r) ^ 2 := by
        calc exp (-b * δ) * (2 * (1 / (1 - r) ^ 2))
            ≤ 1 * (2 * (1 / (1 - r) ^ 2)) := mul_le_r h2 (by positivity)
          _ = 2 / (1 - r) ^ 2 := by ring
      unfold layerConst; dsimp [r] at ha1 ha2; linarith
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, (2 * δ + 2 * (k : ℝ) + 2) * r ^ k :=
      sum_nonneg fun k _ => mul_nonneg (by positivity) (pow_nonneg hr0 k)
    calc |q.coords.ofLp i.succ - p.coords.ofLp i.succ|
        ≤ ∑ k ∈ Finset.range K, ∫ t in S k, vi' t := hstep1
      _ ≤ ∑ k ∈ Finset.range K,
            exp (W.w i U) * ((2 * δ + 2 * (k : ℝ) + 2) * r ^ k) :=
          sum_le_sum hslice
      _ = exp (W.w i U) * ∑ k ∈ Finset.range K, (2 * δ + 2 * (k : ℝ) + 2) * r ^ k :=
          (mul_sum _ _ _).symm
      _ ≤ (exp (W.w i ((ρ + u₀ + u₁) / 2)) * exp (-b * δ)) *
            ((2 * δ + 2) * (1 / (1 - r)) + 2 * (1 / (1 - r) ^ 2)) :=
          mul_le_mul hwU hsum_le hsum_nn (by positivity)
      _ = exp (W.w i ((ρ + u₀ + u₁) / 2)) *
            (exp (-b * δ) * ((2 * δ + 2) * (1 / (1 - r)) + 2 * (1 / (1 - r) ^ 2))) :=
          mul_assoc _ _ _
      _ ≤ exp (W.w i ((ρ + u₀ + u₁) / 2)) * layerConst b :=
          mul_le_l hcoeff (exp_pos _).le
      _ = layerConst b * exp (W.w i ((ρ + u₀ + u₁) / 2)) := mul_comm _ _
  have hct : Continuous (fun ρ : ℝ => layerConst b * exp (W.w i ((ρ + u₀ + u₁) / 2))) :=
    continuous_const.mul (continuous_exp.comp ((W.smooth i).continuous.comp
      (((continuous_id.add continuous_const).add continuous_const).div_const 2)))
  have hseq : Tendsto (fun n : ℕ => dist p q + 1 / ((n : ℝ) + 1)) atTop (𝓝 (dist p q)) := by
    have h := tendsto_const_nhds (x := dist p q).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at h
  have hseq2 : Tendsto (fun n : ℕ => layerConst b *
      exp (W.w i (((dist p q + 1 / ((n : ℝ) + 1)) + u₀ + u₁) / 2))) atTop
      (𝓝 (layerConst b * exp (W.w i ((dist p q + u₀ + u₁) / 2)))) :=
    hct.continuousAt.tendsto.comp hseq
  exact ge_of_tendsto' hseq2 fun n =>
    hfor_lt _ (lt_add_of_pos_right _ (one_div_pos.mpr (Nat.cast_add_one_pos n)))

/-! #### Horospherical translation isometries and discrete finitely generated lattices -/

/-- Horizontal translation vector `(0, τ) ∈ ℝ^{m + 1}`. -/
noncomputable def horoVec (τ : Fin m → ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cases 0 τ)
@[simp] lemma horoVec_zero (τ : Fin m → ℝ) : (horoVec τ).ofLp 0 = 0 := rfl
@[simp] lemma horoVec_succ (τ : Fin m → ℝ) (i : Fin m) : (horoVec τ).ofLp i.succ = τ i := rfl
lemma hV_0 : horoVec (0 : Fin m → ℝ) = 0 := PiLp.ext fun k => Fin.cases rfl (fun _ => rfl) k
lemma hV_add (τ₁ τ₂ : Fin m → ℝ) : horoVec (τ₁ + τ₂) = horoVec τ₁ + horoVec τ₂ :=
  PiLp.ext fun k => Fin.cases (zero_add (0 : ℝ)).symm (fun _ => rfl) k
lemma hV_neg (τ : Fin m → ℝ) : horoVec (-τ) = -horoVec τ :=
  PiLp.ext fun k => Fin.cases (neg_zero (G := ℝ)).symm (fun _ => rfl) k
lemma horoTr_inv (τ : Fin m → ℝ) (p : WarpedSpace W) :
    (⟨(⟨p.coords + horoVec τ⟩ : WarpedSpace W).coords + horoVec (-τ)⟩ : WarpedSpace W) = p := by
  cases p; simp [hV_neg]
lemma horoTr_rinv (τ : Fin m → ℝ) (p : WarpedSpace W) :
    (⟨(⟨p.coords + horoVec (-τ)⟩ : WarpedSpace W).coords + horoVec τ⟩ : WarpedSpace W) = p := by
  cases p; simp [hV_neg]
lemma horoTr_isom (τ : Fin m → ℝ) :
    Isometry (fun p : WarpedSpace W => (⟨p.coords + horoVec τ⟩ : WarpedSpace W)) := by
    have hnonexp : ∀ (σ : Fin m → ℝ) (p q : WarpedSpace W),
        dist (⟨p.coords + horoVec σ⟩ : WarpedSpace W) ⟨q.coords + horoVec σ⟩ ≤ dist p q := by
      intro σ p q
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have hlt : dist p q < dist p q + ε := lt_add_of_pos_right _ hε
      have hed : riemannianEDist (𝓡 (m + 1)) p q < ofReal (dist p q + ε) := by
        change edist p q < ofReal (dist p q + ε); rwa [edist_lt_ofReal]
      obtain ⟨γ, hγ0, hγ1, hγs, hlen, _, _⟩ :=
        exists_lt_locally_constant_of_riemannianEDist_lt hed (zero_lt_one' ℝ)
      let c : ℝ → Euc (m + 1) := fun t => (γ t).coords + horoVec σ
      have hc_orig : ContDiff ℝ 1 (fun t => (γ t).coords) := contMDiff_iff_contDiff.mp
          (((wSm_coords W).of_le (WithTop.coe_le_coe.mpr le_top)).comp hγs)
      have hc : ContDiff ℝ 1 c := hc_orig.add contDiff_const
      have h0 : c 0 = (⟨p.coords + horoVec σ⟩ : WarpedSpace W).coords := by simp [c, hγ0]
      have h1 : c 1 = (⟨q.coords + horoVec σ⟩ : WarpedSpace W).coords := by simp [c, hγ1]
      have hle := wDist_int W (zero_le_one' ℝ) hc h0 h1
      have hd_eq : ∀ t, deriv c t = deriv (fun s => (γ s).coords) t := fun t =>
        ((hc_orig.differentiable one_ne_zero t).hasDerivAt.add_const (horoVec σ)).deriv
      have hu_eq : ∀ t, (c t).ofLp 0 = (γ t).coords.ofLp 0 := fun t => by
        change (γ t).coords.ofLp 0 + (horoVec σ).ofLp 0 = _; simp
      let f : ℝ → ℝ := fun t => sqrt
        ((deriv c t).ofLp 0 ^ 2 + ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) *
          (deriv c t).ofLp i.succ ^ 2)
      have hf_nn : ∀ t, 0 ≤ f t := fun _ => sqrt_nonneg _
      have hf_cont : Continuous f := by
        have hdc := hc.continuous_deriv le_rfl
        have hc0 := (pCLM (m + 1) 0).continuous.comp hc.continuous
        refine continuous_sqrt.comp (Continuous.add ?_ (continuous_finsetSum _ fun i _ => ?_))
        · exact ((pCLM (m + 1) 0).continuous.comp hdc).pow 2
        · exact (continuous_exp.comp (continuous_const.mul ((W.smooth i).continuous.comp hc0))).mul
            (((pCLM (m + 1) i.succ).continuous.comp hdc).pow 2)
      have hpath : pathELength (𝓡 (m + 1)) γ 0 1 = ofReal (∫ t in Icc (0 : ℝ) 1, f t) := by
        rw [pathELength_eq_lintegral_mfderiv_Icc]
        have hlint : ∫⁻ t in Icc (0 : ℝ) 1, ofReal (f t) = ofReal (∫ t in Icc (0 : ℝ) 1, f t) :=
          (ofReal_integral_eq_lintegral_ofReal
            (hf_cont.continuousOn.integrableOn_compact isCompact_Icc)
            (Eventually.of_forall hf_nn)).symm
        rw [← hlint]
        refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        have hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1 : EuclideanSpace ℝ (Fin (m + 1))) =
            deriv c t := by
          have h := wMfd_one W (hc_orig.differentiable one_ne_zero t)
          exact h.trans (hd_eq t).symm
        rw [← ofReal_norm, wNorm W (γ t)]
        exact congrArg (fun r => ofReal (sqrt r))
          (congrArg₂ (· + ·) (congrArg (fun z => z.ofLp 0 ^ 2) hv)
            (sum_congr rfl fun i _ => by rw [hv, hu_eq t]))
      rw [hpath] at hlen
      have hint_lt : ∫ t in Icc (0 : ℝ) 1, f t < dist p q + ε :=
        (ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos dist_nonneg hε)).mp hlen
      exact lt_of_le_of_lt hle hint_lt
    refine Isometry.of_dist_eq fun p q => le_antisymm (hnonexp τ p q) ?_
    have hrev := hnonexp (-τ) ⟨p.coords + horoVec τ⟩ ⟨q.coords + horoVec τ⟩
    simpa [hV_neg] using hrev

/-- Horospherical translation `(u, v) ↦ (u, v + τ)` as an isometry of `WarpedSpace W`. -/
noncomputable def horoTranslate (τ : Fin m → ℝ) : WarpedSpace W ≃ᵢ WarpedSpace W where
  toFun p := ⟨p.coords + horoVec τ⟩
  invFun p := ⟨p.coords + horoVec (-τ)⟩
  left_inv := horoTr_inv W τ
  right_inv := horoTr_rinv W τ
  isometry_toFun := horoTr_isom W τ
@[simp] lemma hTr_c (τ : Fin m → ℝ) (p : WarpedSpace W) :
    (horoTranslate W τ p).coords = p.coords + horoVec τ := by
  simp [horoTranslate]
@[simp] lemma hTr_0 (τ : Fin m → ℝ) (p : WarpedSpace W) :
    (horoTranslate W τ p).coords.ofLp 0 = p.coords.ofLp 0 := by
  simp [hTr_c]
@[simp] lemma hTr_s (τ : Fin m → ℝ) (p : WarpedSpace W) (i : Fin m) :
    (horoTranslate W τ p).coords.ofLp i.succ = p.coords.ofLp i.succ + τ i := by
  simp [hTr_c]
lemma horoLat_one : horoTranslate W (fun i : Fin m =>
    ((toAdd (1 : Multiplicative (Fin m → ℤ)) i : ℤ) : ℝ)) = 1 :=
  IsometryEquiv.ext fun p => by
    have hz : (fun i : Fin m => ((toAdd (1 : Multiplicative (Fin m → ℤ)) i : ℤ) : ℝ)) = 0 :=
      funext fun _ => Int.cast_zero
    rcases p with ⟨c⟩
    exact congrArg WarpedSpace.mk (by change c + horoVec _ = c; rw [hz, hV_0, add_zero])
lemma horoLat_mul (z₁ z₂ : Multiplicative (Fin m → ℤ)) :
    horoTranslate W (fun i => ((toAdd (z₁ * z₂) i : ℤ) : ℝ)) =
      horoTranslate W (fun i => ((toAdd z₁ i : ℤ) : ℝ)) *
        horoTranslate W (fun i => ((toAdd z₂ i : ℤ) : ℝ)) :=
  IsometryEquiv.ext fun p => by
    have ha : (fun i : Fin m => ((toAdd (z₁ * z₂) i : ℤ) : ℝ)) =
        (fun i => ((toAdd z₁ i : ℤ) : ℝ)) +
          (fun i => ((toAdd z₂ i : ℤ) : ℝ)) := by ext i; simp [toAdd_mul]
    have hc : (horoTranslate W (fun i => ((toAdd (z₁ * z₂) i : ℤ) : ℝ)) p).coords =
        (horoTranslate W (fun i => ((toAdd z₁ i : ℤ) : ℝ))
          (horoTranslate W (fun i => ((toAdd z₂ i : ℤ) : ℝ)) p)).coords := by
      rw [hTr_c, hTr_c, hTr_c, ha, hV_add, add_comm (horoVec _)]
      exact (add_assoc _ _ _).symm
    exact congrArg WarpedSpace.mk hc
/-- Horospherical `ℤ^m` lattice homomorphism into `Isom(WarpedSpace W)`. -/
noncomputable def hLatHom : Multiplicative (Fin m → ℤ) →* (WarpedSpace W ≃ᵢ WarpedSpace W) where
  toFun z := horoTranslate W (fun i => ((toAdd z i : ℤ) : ℝ))
  map_one' := horoLat_one W
  map_mul' := horoLat_mul W
@[simp] lemma hLat_0 (z : Multiplicative (Fin m → ℤ)) (p : WarpedSpace W) :
    (hLatHom W z p).coords.ofLp 0 = p.coords.ofLp 0 := by
  simp [hLatHom]
@[simp] lemma hLat_s (z : Multiplicative (Fin m → ℤ)) (p : WarpedSpace W) (i : Fin m) :
    (hLatHom W z p).coords.ofLp i.succ = p.coords.ofLp i.succ + ((toAdd z i : ℤ) : ℝ) := by
  simp [hLatHom]
lemma hLat_inj : Injective (hLatHom W) := by
  intro z₁ z₂ h
  apply toAdd.injective
  ext i
  have hp := congrArg (fun g : WarpedSpace W ≃ᵢ WarpedSpace W => (g ⟨0⟩).coords.ofLp i.succ) h
  simp only [hLat_s, PiLp.zero_apply, zero_add] at hp; exact Int.cast_injective hp

/-- Full horospherical lattice subgroup `Γ ≅ ℤ^m` of `Isom(WarpedSpace W)`. -/
noncomputable def warpedLatticeSubgroup : Subgroup (WarpedSpace W ≃ᵢ WarpedSpace W) :=
  (hLatHom W).range
lemma wLat_disc {b : ℝ} (hb : 0 < b) (hwb : ∀ (i : Fin m) (u : ℝ), b ≤ deriv (W.w i) u) :
    IsDiscreteIsometrySubgroup (warpedLatticeSubgroup W) := by
  refine (isDiscreteIsometrySubgroup_iff_orbital_finite (warpedLatticeSubgroup W)).mpr ?_
  intro x ρ
  let u₀ : ℝ := x.coords.ofLp 0
  let R : Fin m → ℕ := fun i => Nat.ceil (layerConst b * exp (W.w i (u₀ + max ρ 0 / 2)))
  let box : Set (Fin m → ℤ) := Set.pi Set.univ fun i => Icc (-(R i : ℤ)) (R i : ℤ)
  have hbox_fin : box.Finite := Set.Finite.pi fun _ => finite_Icc _ _
  let lift : (Fin m → ℤ) → warpedLatticeSubgroup W := fun z => (hLatHom W).rangeRestrict (ofAdd z)
  have hsub : {γ : warpedLatticeSubgroup W | dist x ((γ : WarpedSpace W ≃ᵢ WarpedSpace W) x) ≤ ρ} ⊆
      lift '' box := by
    rintro ⟨_, ⟨z, rfl⟩⟩ hdist
    refine ⟨toAdd z, fun i _ => ?_, rfl⟩
    have hle := wCoord_le W hb hwb x (hLatHom W z x) i
    have h1 : (hLatHom W z x).coords.ofLp 0 = u₀ := hLat_0 W z x
    have hvi : (hLatHom W z x).coords.ofLp i.succ - x.coords.ofLp i.succ = (toAdd z i : ℝ) := by
      rw [hLat_s]; ring
    rw [h1, hvi] at hle
    have harg : (dist x (hLatHom W z x) + u₀ + u₀) / 2 ≤ u₀ + max ρ 0 / 2 := by
      have hd : dist x (hLatHom W z x) ≤ max ρ 0 := le_trans hdist (le_max_left ρ 0)
      linarith
    have hmono : W.w i ((dist x (hLatHom W z x) + u₀ + u₀) / 2) ≤ W.w i (u₀ + max ρ 0 / 2) := by
      have hm1 := wSub_ge (W.smooth i) (hwb i) harg
      linarith [mul_nonneg hb.le (sub_nonneg.mpr harg)]
    have habs : |(toAdd z i : ℝ)| ≤ (R i : ℝ) := (hle.trans (mul_le_l (exp_le_exp.mpr hmono)
        (lC_pos hb).le)).trans (le_ceil _)
    rw [abs_le] at habs
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  exact (hbox_fin.image lift).subset hsub
lemma horoCyc_one (hm : 0 < m) :
    (ofAdd (Pi.single (⟨0, hm⟩ : Fin m) (toAdd (1 : Multiplicative ℤ))) :
      Multiplicative (Fin m → ℤ)) = 1 := by simp
lemma horoCyc_mul (hm : 0 < m) (k₁ k₂ : Multiplicative ℤ) :
    (ofAdd (Pi.single (⟨0, hm⟩ : Fin m) (toAdd (k₁ * k₂))) : Multiplicative (Fin m → ℤ)) =
      ofAdd (Pi.single ⟨0, hm⟩ (toAdd k₁)) * ofAdd (Pi.single ⟨0, hm⟩ (toAdd k₂)) := by
  simp [Pi.single_add]
/-- Cyclic horospherical homomorphism into `Isom(WarpedSpace W)`. -/
noncomputable def hCycHom (hm : 0 < m) : Multiplicative ℤ →* (WarpedSpace W ≃ᵢ WarpedSpace W) :=
  (hLatHom W).comp
    { toFun := fun k => ofAdd (Pi.single ⟨0, hm⟩ (toAdd k))
      map_one' := horoCyc_one hm
      map_mul' := horoCyc_mul hm }
lemma hCyc_inj (hm : 0 < m) : Injective (hCycHom W hm) := by
  intro k₁ k₂ h
  have h' : hLatHom W (ofAdd (Pi.single ⟨0, hm⟩ (toAdd k₁))) =
      hLatHom W (ofAdd (Pi.single ⟨0, hm⟩ (toAdd k₂))) := h
  have hz := hLat_inj W h'
  apply toAdd.injective
  have h0 := congrArg (fun z : Multiplicative (Fin m → ℤ) => toAdd z ⟨0, hm⟩) hz
  simpa using h0

/-- Cyclic horospherical subgroup `Γ ≅ ℤ` of `Isom(WarpedSpace W)`. -/
noncomputable def warpedCyclicSubgroup (hm : 0 < m) : Subgroup (WarpedSpace W ≃ᵢ WarpedSpace W) :=
  (hCycHom W hm).range
lemma warpedCyclicSubgroup_le (hm : 0 < m) :
    warpedCyclicSubgroup W hm ≤ warpedLatticeSubgroup W := by
  rintro _ ⟨k, rfl⟩
  exact ⟨ofAdd (Pi.single ⟨0, hm⟩ (toAdd k)), rfl⟩
lemma warpedCyclicSubgroup_equiv (hm : 0 < m) :
    Nonempty (warpedCyclicSubgroup W hm ≃* Multiplicative ℤ) :=
  ⟨(MulEquiv.ofBijective (hCycHom W hm).rangeRestrict
    ⟨fun _ _ h => hCyc_inj W hm (congrArg Subtype.val h),
      (hCycHom W hm).rangeRestrict_surjective⟩).symm⟩
lemma wCyc_fg (hm : 0 < m) : Group.FG (warpedCyclicSubgroup W hm) := by
  have hfg : AddGroup.FG ℤ := AddGroup.fg_iff.mpr ⟨{1}, by
    rw [eq_top_iff]; intro k _
    have hk : k • (1 : ℤ) ∈ AddSubgroup.closure ({1} : Set ℤ) :=
      zsmul_mem (AddSubgroup.subset_closure (Set.mem_singleton (1 : ℤ))) k
    rwa [zsmul_eq_mul, mul_one] at hk,
    Set.finite_singleton 1⟩
  have _ : Group.FG (Multiplicative ℤ) := AddGroup.fg_iff_mul_fg.mp hfg
  exact Group.fg_of_surjective (hCycHom W hm).rangeRestrict_surjective
lemma wCyc_disc (hm : 0 < m) {b : ℝ} (hb : 0 < b)
    (hwb : ∀ (i : Fin m) (u : ℝ), b ≤ deriv (W.w i) u) :
    IsDiscreteIsometrySubgroup (warpedCyclicSubgroup W hm) := by
  intro K L hK hL
  let incl : warpedCyclicSubgroup W hm → warpedLatticeSubgroup W :=
    fun γ => ⟨γ.1, warpedCyclicSubgroup_le W hm γ.2⟩
  have hinj : Injective incl := fun a b h =>
    Subtype.ext (congrArg (fun g : warpedLatticeSubgroup W => g.1) h)
  exact ((wLat_disc W hb hwb hK hL).preimage hinj.injOn).subset fun _ hγ => hγ

/-! #### Sharp two-sided orbital-counting and Riemannian ball-volume bounds on `WarpedSpace W` -/
private lemma int_abs_le_card_bounds {R : ℝ} (hR : 0 ≤ R) :
    let s : Finset ℤ := Finset.Icc (-(Nat.floor R : ℤ)) (Nat.floor R : ℤ)
    (∀ k : ℤ, k ∈ s ↔ |(k : ℝ)| ≤ R) ∧ R ≤ (s.card : ℝ) ∧ (s.card : ℝ) ≤ 2 * R + 1 := by
  intro s
  have hmem : ∀ k : ℤ, k ∈ s ↔ |(k : ℝ)| ≤ R := fun k => by
    rw [Finset.mem_Icc, abs_le]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have hfl : (Nat.floor R : ℝ) ≤ R := floor_le hR
      have hk1 : -(Nat.floor R : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
      have hk2 : (k : ℝ) ≤ (Nat.floor R : ℝ) := by exact_mod_cast h2
      exact ⟨by linarith, by linarith⟩
    · constructor
      · by_cases hk : 0 ≤ k
        · linarith [Int.natCast_nonneg (Nat.floor R)]
        · have hnk : 0 ≤ -k := by omega
          have hle : ((-k).toNat : ℝ) ≤ R := by
            have hc : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg hnk
            have hcr : ((-k).toNat : ℝ) = -(k : ℝ) := by exact_mod_cast hc
            linarith
          have hfl : ((-k).toNat : ℤ) ≤ (Nat.floor R : ℤ) := Int.ofNat_le.mpr (le_floor hle)
          omega
      · by_cases hk : k ≤ 0
        · linarith [Int.natCast_nonneg (Nat.floor R)]
        · have hpk : 0 ≤ k := by omega
          have hle : (k.toNat : ℝ) ≤ R := by
            have hc : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hpk
            have hcr : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast hc
            linarith
          have hfl : (k.toNat : ℤ) ≤ (Nat.floor R : ℤ) := Int.ofNat_le.mpr (le_floor hle)
          omega
  have hcard : (s.card : ℝ) = 2 * (Nat.floor R : ℝ) + 1 := by
    have hc : s.card = 2 * Nat.floor R + 1 := by dsimp [s]; rw [Int.card_Icc]; omega
    rw [hc]; push_cast; ring
  have hlo : R ≤ (s.card : ℝ) := by
    rw [hcard]
    have hlt : R < (Nat.floor R : ℝ) + 1 := lt_floor_add_one R
    have hnn : (0 : ℝ) ≤ (Nat.floor R : ℝ) := Nat.cast_nonneg _
    by_cases h1 : R < 1
    · linarith
    · have hge1 : 1 ≤ Nat.floor R := le_floor (by exact_mod_cast le_of_not_gt h1)
      have hge1r : (1 : ℝ) ≤ (Nat.floor R : ℝ) := by exact_mod_cast hge1
      linarith
  have hhi : (s.card : ℝ) ≤ 2 * R + 1 := by rw [hcard]; linarith [floor_le hR]
  exact ⟨hmem, hlo, hhi⟩
lemma wCyc_bds (hm : 0 < m) {b a : ℝ} (hb : 0 < b)
    (hwb : ∀ (i : Fin m) (u : ℝ), b ≤ deriv (W.w i) u)
    (hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ a)
    (x : WarpedSpace W) {ρ : ℝ} (hρ : 2 ≤ ρ) :
    let u₀ : ℝ := x.coords.ofLp 0
    let i₀ : Fin m := ⟨0, hm⟩
    exp (-a / 2) * exp (W.w i₀ (u₀ + ρ / 2)) ≤ (orbitalCount (warpedCyclicSubgroup W hm) x ρ : ℝ) ∧
    (orbitalCount (warpedCyclicSubgroup W hm) x ρ : ℝ) ≤
      2 * layerConst b * exp (W.w i₀ (u₀ + ρ / 2)) + 1 := by
  intro u₀ i₀
  let f : ℤ → (WarpedSpace W ≃ᵢ WarpedSpace W) := fun k => hCycHom W hm (ofAdd k)
  have hf_inj : Injective f := (hCyc_inj W hm).comp ofAdd.injective
  let Z : Set ℤ := {k | dist x (f k x) ≤ ρ}
  have horb_eq : {γ : warpedCyclicSubgroup W hm |
      dist x ((γ : WarpedSpace W ≃ᵢ WarpedSpace W) x) ≤ ρ} =
      (fun k : ℤ => (hCycHom W hm).rangeRestrict (ofAdd k)) '' Z := by
    ext ⟨γ, hγ⟩
    exact ⟨fun hd => by rcases hγ with ⟨k, rfl⟩; exact ⟨toAdd k, hd, rfl⟩,
      fun ⟨k, hd, hk⟩ => by
        have h1 : f k = γ := congrArg Subtype.val hk
        exact h1 ▸ hd⟩
  have hfk_zero : ∀ k : ℤ, (f k x).coords.ofLp 0 = u₀ := fun k =>
    hLat_0 W (ofAdd (Pi.single i₀ k)) x
  have hfk_succ : ∀ (k : ℤ) (j : Fin m), (f k x).coords.ofLp j.succ - x.coords.ofLp j.succ =
        ((Pi.single (M := fun _ : Fin m => ℤ) i₀ k j : ℤ) : ℝ) :=
    fun k j => by
      have hs := hLat_s W (ofAdd (Pi.single (M := fun _ : Fin m => ℤ) i₀ k)) x j
      have hs' : (f k x).coords.ofLp j.succ =
        x.coords.ofLp j.succ + ((Pi.single (M := fun _ : Fin m => ℤ) i₀ k j : ℤ) : ℝ) := hs
      linarith
  let Rhi : ℝ := layerConst b * exp (W.w i₀ (u₀ + ρ / 2))
  let Rlo : ℝ := exp (W.w i₀ (u₀ + ρ / 2 - 1 / 2))
  let Bhi : Finset ℤ := Finset.Icc (-(Nat.floor Rhi : ℤ)) (Nat.floor Rhi : ℤ)
  let Blo : Finset ℤ := Finset.Icc (-(Nat.floor Rlo : ℤ)) (Nat.floor Rlo : ℤ)
  have hZ_sub : Z ⊆ (Bhi : Set ℤ) := fun k hk => by
    rw [Finset.mem_coe, (int_abs_le_card_bounds (mul_nonneg (lC_pos hb).le (exp_pos _).le)).1]
    have hle := wCoord_le W hb hwb x (f k x) i₀
    have hfki : (f k x).coords.ofLp i₀.succ - x.coords.ofLp i₀.succ = (k : ℝ) := by
      simpa using hfk_succ k i₀
    rw [hfk_zero k, hfki] at hle
    have harg : (dist x (f k x) + u₀ + u₀) / 2 ≤ u₀ + ρ / 2 := by
      linarith [show dist x (f k x) ≤ ρ from hk]
    have hwmono : W.w i₀ ((dist x (f k x) + u₀ + u₀) / 2) ≤ W.w i₀ (u₀ + ρ / 2) := by
      have hm1 := wSub_ge (W.smooth i₀) (hwb i₀) harg
      linarith [mul_nonneg hb.le (sub_nonneg.mpr harg)]
    exact hle.trans (mul_le_l (exp_le_exp.mpr hwmono) (lC_pos hb).le)
  have hlo_sub : (Blo : Set ℤ) ⊆ Z := fun k hk => by
    rw [Finset.mem_coe, (int_abs_le_card_bounds (exp_pos _).le).1] at hk
    let U : ℝ := u₀ + ρ / 2 - 1 / 2
    have hU : u₀ ≤ U := by dsimp [U]; linarith
    have hbr := wBridge W x (f k x) (U := U) hU ((hfk_zero k).symm ▸ hU)
    rw [hfk_zero k] at hbr
    have hsum : ∑ i : Fin m, exp (-2 * W.w i U) *
        ((f k x).coords.ofLp i.succ - x.coords.ofLp i.succ) ^ 2 ≤ 1 := by
      rw [sum_eq_single i₀]
      · have hfki : (f k x).coords.ofLp i₀.succ - x.coords.ofLp i₀.succ = (k : ℝ) := by
          simpa using hfk_succ k i₀
        rw [hfki, ← sq_abs]
        calc exp (-2 * W.w i₀ U) * |(k : ℝ)| ^ 2
            ≤ exp (-2 * W.w i₀ U) * Rlo ^ 2 :=
              mul_le_l (pow_le_pow_left₀ (abs_nonneg _) hk 2) (exp_pos _).le
          _ = 1 := by
              dsimp [Rlo, U]; rw [← exp_nat_mul, ← exp_add]
              have h0 : -2 * W.w i₀ (u₀ + ρ / 2 - 1 / 2) +
                  (2 : ℕ) * W.w i₀ (u₀ + ρ / 2 - 1 / 2) = 0 := by push_cast; ring
              rw [h0, exp_zero]
      · intro j _ hji
        have hfkj : (f k x).coords.ofLp j.succ - x.coords.ofLp j.succ = 0 := by
          simpa [Pi.single_eq_of_ne hji] using hfk_succ k j
        simp [hfkj]
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    have hsq1 := Real.sqrt_le_one.mpr hsum
    change dist x (f k x) ≤ ρ
    linarith [show 2 * U - u₀ - u₀ = ρ - 1 by dsimp [U]; ring]
  have hZ_fin : Z.Finite := Bhi.finite_toSet.subset hZ_sub
  have hncard : orbitalCount (warpedCyclicSubgroup W hm) x ρ = Z.ncard := by
    have hinj : Injective (fun k : ℤ => (hCycHom W hm).rangeRestrict (ofAdd k)) :=
      fun _ _ h => hf_inj (congrArg Subtype.val h)
    change ({γ : warpedCyclicSubgroup W hm |
      dist x ((γ : WarpedSpace W ≃ᵢ WarpedSpace W) x) ≤ ρ}).ncard = Z.ncard
    rw [horb_eq]; exact ncard_image_of_injective Z hinj
  constructor
  · have h1 : (Blo.card : ℝ) ≤ (Z.ncard : ℝ) := by
      exact_mod_cast (ncard_coe_finset Blo ▸ ncard_le_ncard hlo_sub hZ_fin)
    have h2 : Rlo ≤ (Blo.card : ℝ) := (int_abs_le_card_bounds (exp_pos _).le).2.1
    have hw : W.w i₀ (u₀ + ρ / 2) - a / 2 ≤ W.w i₀ (u₀ + ρ / 2 - 1 / 2) := by
      have hm1 := wSub_le (W.smooth i₀) (hwa i₀)
        (by linarith : u₀ + ρ / 2 - 1 / 2 ≤ u₀ + ρ / 2)
      linarith
    have h3 : exp (-a / 2) * exp (W.w i₀ (u₀ + ρ / 2)) ≤ Rlo := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    rw [hncard]; exact h3.trans (h2.trans h1)
  · have h1 : (Z.ncard : ℝ) ≤ (Bhi.card : ℝ) := by
      exact_mod_cast (ncard_coe_finset Bhi ▸ ncard_le_ncard hZ_sub Bhi.finite_toSet)
    have h2 : (Bhi.card : ℝ) ≤ 2 * Rhi + 1 :=
      (int_abs_le_card_bounds (mul_nonneg (lC_pos hb).le (exp_pos _).le)).2.2
    rw [hncard]; exact h1.trans (h2.trans_eq (by dsimp [Rhi]; ring))
lemma wVol_box {a₀ b₀ : ℝ} (v₀ : Fin m → ℝ) {L : Fin m → ℝ → ℝ}
    (hL_nn : ∀ i u, 0 ≤ L i u) (hL_cont : ∀ i, Continuous (L i)) :
    warpedVolume W {q : WarpedSpace W |
      q.coords.ofLp 0 ∈ Icc a₀ b₀ ∧
        ∀ i : Fin m, |q.coords.ofLp i.succ - v₀ i| ≤ L i (q.coords.ofLp 0)} =
      ofReal (∫ u in Icc a₀ b₀, (∏ i : Fin m, (2 * L i u)) * exp (-∑ i : Fin m, W.w i u)) := by
  let S : Set (WarpedSpace W) := {q |
    q.coords.ofLp 0 ∈ Icc a₀ b₀ ∧
      ∀ i : Fin m, |q.coords.ofLp i.succ - v₀ i| ≤ L i (q.coords.ofLp 0)}
  have hS_closed : IsClosed S := by
    have h0 : Continuous (fun q : WarpedSpace W => q.coords.ofLp 0) :=
      (pCLM (m + 1) 0).continuous.comp continuous_induced_dom
    have h1 : IsClosed {q : WarpedSpace W | q.coords.ofLp 0 ∈ Icc a₀ b₀} :=
      isClosed_Icc.preimage h0
    have h2 : IsClosed {q : WarpedSpace W |
        ∀ i : Fin m, |q.coords.ofLp i.succ - v₀ i| ≤ L i (q.coords.ofLp 0)} := by
      have heq : {q : WarpedSpace W |
          ∀ i : Fin m, |q.coords.ofLp i.succ - v₀ i| ≤ L i (q.coords.ofLp 0)} =
          ⋂ i : Fin m, {q | |q.coords.ofLp i.succ - v₀ i| ≤ L i (q.coords.ofLp 0)} := by
        ext q; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_le
        (((pCLM (m + 1) i.succ).continuous.comp continuous_induced_dom).sub
          continuous_const).abs ((hL_cont i).comp h0)
    exact h1.inter h2
  rw [warpedVolume_apply W hS_closed.measurableSet]
  let e1 : Euc (m + 1) ≃ᵐ (Fin (m + 1) → ℝ) := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  let e2 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmp1 : MeasurePreserving e1 volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
  have hmp2 : MeasurePreserving e2 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  let e : Euc (m + 1) ≃ᵐ ℝ × (Fin m → ℝ) := e1.trans e2
  have hmp : MeasurePreserving e volume volume := hmp2.comp hmp1
  let P : Set (ℝ × (Fin m → ℝ)) :=
    {p | p.1 ∈ Icc a₀ b₀ ∧ ∀ i : Fin m, p.2 i ∈ Icc (v₀ i - L i p.1) (v₀ i + L i p.1)}
  have hP_meas : MeasurableSet P := by
    have hclosed : IsClosed P := by
      have h1 : IsClosed {p : ℝ × (Fin m → ℝ) | p.1 ∈ Icc a₀ b₀} :=
        isClosed_Icc.preimage continuous_fst
      have h2 : IsClosed {p : ℝ × (Fin m → ℝ) |
          ∀ i : Fin m, p.2 i ∈ Icc (v₀ i - L i p.1) (v₀ i + L i p.1)} := by
        have heq : {p : ℝ × (Fin m → ℝ) |
            ∀ i : Fin m, p.2 i ∈ Icc (v₀ i - L i p.1) (v₀ i + L i p.1)} =
            ⋂ i : Fin m, {p | v₀ i - L i p.1 ≤ p.2 i ∧ p.2 i ≤ v₀ i + L i p.1} := by
          ext p; simp [mem_Icc]
        rw [heq]
        exact isClosed_iInter fun i =>
          (isClosed_le (continuous_const.sub ((hL_cont i).comp continuous_fst))
            ((continuous_apply i).comp continuous_snd)).inter
          (isClosed_le ((continuous_apply i).comp continuous_snd)
            (continuous_const.add ((hL_cont i).comp continuous_fst)))
      exact h1.inter h2
    exact hclosed.measurableSet
  have hpre : e ⁻¹' P = WarpedSpace.coords '' S := by
    ext y
    have he1 : (e y).1 = y.ofLp 0 := rfl
    have he2 : ∀ i : Fin m, (e y).2 i = y.ofLp i.succ := fun _ => rfl
    refine ⟨fun ⟨h0, hs⟩ => ⟨⟨y⟩, ⟨h0, fun i => abs_sub_le_iff.mpr ?_⟩, rfl⟩,
      fun ⟨q, ⟨h0, hs⟩, hq⟩ => ?_⟩
    · have hsi : v₀ i - L i (y.ofLp 0) ≤ y.ofLp i.succ ∧
          y.ofLp i.succ ≤ v₀ i + L i (y.ofLp 0) := hs i
      exact ⟨by linarith [hsi.2], by linarith [hsi.1]⟩
    · subst hq
      refine ⟨h0, fun i => ?_⟩
      have hsi := abs_sub_le_iff.mp (hs i)
      change v₀ i - L i (q.coords.ofLp 0) ≤ q.coords.ofLp i.succ ∧
        q.coords.ofLp i.succ ≤ v₀ i + L i (q.coords.ofLp 0)
      exact ⟨by linarith [hsi.2], by linarith [hsi.1]⟩
  let g : ℝ → ℝ≥0∞ := fun u => ofReal (exp (-∑ i : Fin m, W.w i u))
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp (continuous_exp.comp
      (continuous_finsetSum _ (fun i _ => (W.smooth i).continuous)).neg).measurable
  have htrans : ∫⁻ y in WarpedSpace.coords '' S, g (y.ofLp 0) =
      ∫⁻ p : ℝ × (Fin m → ℝ), P.indicator (fun p => g p.1) p := by
    rw [← lintegral_indicator (by rw [← hpre]; exact e.measurable hP_meas)]
    have hind : (WarpedSpace.coords '' S).indicator (fun y => g (y.ofLp 0)) =
        (P.indicator fun p => g p.1) ∘ e := by
      ext y
      have he1 : (e y).1 = y.ofLp 0 := rfl
      by_cases hy : e y ∈ P
      · have hy' : y ∈ WarpedSpace.coords '' S := by rw [← hpre]; exact hy
        simp [hy, hy', he1]
      · have hy' : y ∉ WarpedSpace.coords '' S := fun h => hy (by rw [← hpre] at h; exact h)
        simp [hy, hy']
    have hfn_meas : Measurable (P.indicator fun p : ℝ × (Fin m → ℝ) => g p.1) :=
      (hg_meas.comp measurable_fst).indicator hP_meas
    rw [hind]; exact hmp.lintegral_comp hfn_meas
  change ∫⁻ y in WarpedSpace.coords '' S, g (y.ofLp 0) = _
  have hprod_eq : ∫⁻ p : ℝ × (Fin m → ℝ), P.indicator (fun p => g p.1) p =
      ∫⁻ u : ℝ, ∫⁻ v : Fin m → ℝ, P.indicator (fun p => g p.1) (u, v) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod (P.indicator fun p : ℝ × (Fin m → ℝ) => g p.1)
      ((hg_meas.comp measurable_fst).indicator hP_meas).aemeasurable
  rw [htrans, hprod_eq]
  have hslice : ∀ u : ℝ, ∫⁻ v : Fin m → ℝ, P.indicator (fun p => g p.1) (u, v) =
      (Icc a₀ b₀).indicator (fun u =>
        ofReal ((∏ i : Fin m, (2 * L i u)) * exp (-∑ i : Fin m, W.w i u))) u := by
    intro u
    by_cases hu : u ∈ Icc a₀ b₀
    · let B : Set (Fin m → ℝ) := Set.pi Set.univ fun i => Icc (v₀ i - L i u) (v₀ i + L i u)
      have hind_eq : (fun v : Fin m → ℝ => P.indicator (fun p => g p.1) (u, v)) =
          B.indicator (fun _ => g u) := by
        ext v
        by_cases hv : v ∈ B
        · have hp : (u, v) ∈ P := ⟨hu, fun i => hv i (mem_univ i)⟩
          simp [hp, hv]
        · have hp : (u, v) ∉ P := fun h => hv fun i _ => h.2 i
          simp [hp, hv]
      have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
      have hB_vol : volume B = ofReal (∏ i : Fin m, (2 * L i u)) := by
        rw [volume_pi_pi, ofReal_prod_of_nonneg (fun i _ => mul_nonneg zero_le_two (hL_nn i u))]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.volume_Icc]
        congr 1; ring
      rw [hind_eq, lintegral_indicator hB_meas, setLIntegral_const, hB_vol,
        Set.indicator_of_mem hu, mul_comm,
        ← ofReal_mul (Finset.prod_nonneg fun i _ => mul_nonneg zero_le_two (hL_nn i u))]
    · have hind_zero : ∀ v : Fin m → ℝ, P.indicator (fun p => g p.1) (u, v) = 0 := fun v =>
        Set.indicator_of_notMem (fun h => hu h.1) _
      simp [hind_zero, hu]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc]
  have hfn_cont : Continuous (fun u : ℝ =>
      (∏ i : Fin m, (2 * L i u)) * exp (-∑ i : Fin m, W.w i u)) :=
    (continuous_finsetProd _ fun i _ => continuous_const.mul (hL_cont i)).mul
      (continuous_exp.comp (continuous_finsetSum _ fun i _ => (W.smooth i).continuous).neg)
  have hfn_nn : ∀ u, 0 ≤ (∏ i : Fin m, (2 * L i u)) * exp (-∑ i : Fin m, W.w i u) :=
    fun u => mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg zero_le_two (hL_nn i u))
      (exp_pos _).le
  exact (ofReal_integral_eq_lintegral_ofReal
    (hfn_cont.continuousOn.integrableOn_compact isCompact_Icc)
    (Eventually.of_forall hfn_nn)).symm
lemma wVol_bpos (x : WarpedSpace W) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < ballVolume (warpedVolume W) x ρ ∧ warpedVolume W (Metric.ball x ρ) < ⊤ := by
  have hfin : warpedVolume W (Metric.ball x ρ) < ⊤ := by
    have hK : IsCompact (WarpedSpace.coords '' closedBall x ρ) :=
      (isCompact_closedBall x ρ).image continuous_induced_dom
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    have hsub : WarpedSpace.coords '' Metric.ball x ρ ⊆ Metric.ball 0 (max R 1) :=
      (Set.image_mono Metric.ball_subset_closedBall).trans
        (hR.trans (Metric.ball_subset_ball (le_max_left R 1)))
    have hct : Continuous (fun y : Euc (m + 1) => exp (-∑ i : Fin m, W.w i (y.ofLp 0))) :=
      continuous_exp.comp (continuous_finsetSum _ fun i _ =>
        (W.smooth i).continuous.comp (pCLM (m + 1) 0).continuous).neg
    obtain ⟨yM, _, hyM⟩ := (isCompact_closedBall (0 : Euc (m + 1)) (max R 1)).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr (by positivity)) hct.continuousOn
    rw [warpedVolume_apply W isOpen_ball.measurableSet]
    calc ∫⁻ y in WarpedSpace.coords '' Metric.ball x ρ,
            ofReal (exp (-∑ i : Fin m, W.w i (y.ofLp 0)))
        ≤ ∫⁻ y in Metric.ball (0 : Euc (m + 1)) (max R 1),
            ofReal (exp (-∑ i : Fin m, W.w i (y.ofLp 0))) :=
          lintegral_mono_set hsub
      _ ≤ ∫⁻ _y in Metric.ball (0 : Euc (m + 1)) (max R 1),
            ofReal (exp (-∑ i : Fin m, W.w i (yM.ofLp 0))) :=
          setLIntegral_mono' measurableSet_ball fun y hy =>
            ofReal_le_ofReal (hyM (Metric.ball_subset_closedBall hy))
      _ = ofReal (exp (-∑ i : Fin m, W.w i (yM.ofLp 0))) *
            volume (Metric.ball (0 : Euc (m + 1)) (max R 1)) := by
          rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hpos : 0 < warpedVolume W (Metric.ball x ρ) := by
    have hopen : IsOpen (WarpedSpace.coords '' Metric.ball x ρ) :=
      (wChart W).isOpenMap _ isOpen_ball
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x.coords ⟨x, Metric.mem_ball_self hρ, rfl⟩
    have hct : Continuous (fun y : Euc (m + 1) => exp (-∑ i : Fin m, W.w i (y.ofLp 0))) :=
      continuous_exp.comp (continuous_finsetSum _ fun i _ =>
        (W.smooth i).continuous.comp (pCLM (m + 1) 0).continuous).neg
    obtain ⟨ym, _, hym⟩ := (isCompact_closedBall x.coords δ).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hδ.le) hct.continuousOn
    rw [warpedVolume_apply W isOpen_ball.measurableSet]
    have hle : ofReal (exp (-∑ i : Fin m, W.w i (ym.ofLp 0))) * volume (Metric.ball x.coords δ) ≤
        ∫⁻ y in WarpedSpace.coords '' Metric.ball x ρ,
          ofReal (exp (-∑ i : Fin m, W.w i (y.ofLp 0))) := by
      calc ofReal (exp (-∑ i : Fin m, W.w i (ym.ofLp 0))) *
              volume (Metric.ball x.coords δ)
          = ∫⁻ _y in Metric.ball x.coords δ, ofReal (exp (-∑ i : Fin m, W.w i (ym.ofLp 0))) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in Metric.ball x.coords δ,
              ofReal (exp (-∑ i : Fin m, W.w i (y.ofLp 0))) :=
            setLIntegral_mono' measurableSet_ball fun y hy =>
              ofReal_le_ofReal (hym (Metric.ball_subset_closedBall hy))
        _ ≤ _ := lintegral_mono_set hball
    exact lt_of_lt_of_le (ENNReal.mul_pos (ofReal_pos.mpr (exp_pos _)).ne'
      (Metric.measure_ball_pos volume x.coords hδ).ne') hle
  exact ⟨ENNReal.toReal_pos hpos.ne' hfin.ne, hfin⟩
lemma wBall_bds (hm : 0 < m) {b a : ℝ} (hb : 0 < b)
    (hwb : ∀ (i : Fin m) (u : ℝ), b ≤ deriv (W.w i) u)
    (hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ a)
    (x : WarpedSpace W) {ρ : ℝ} (hρ : 2 < ρ) :
    let u₀ : ℝ := x.coords.ofLp 0
    (2 * exp (-a) / sqrt (m : ℝ)) ^ m * (∫ u in Icc (u₀ - ρ + 2) (u₀ + ρ - 2),
          exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u))) ≤
      ballVolume (warpedVolume W) x ρ ∧
    ballVolume (warpedVolume W) x ρ ≤ (2 * layerConst b) ^ m * (∫ u in Icc (u₀ - ρ) (u₀ + ρ),
          exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u))) := by
  intro u₀
  let v₀ : Fin m → ℝ := fun i => x.coords.ofLp i.succ
  have hρ0 : 0 < ρ := by linarith
  have hfin := (wVol_bpos W x hρ0).2
  have hmrp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < sqrt (m : ℝ) := sqrt_pos.mpr hmrp
  constructor
  · -- Lower fibered box inside `Metric.ball x ρ`.
    let Llo : Fin m → ℝ → ℝ := fun i u => exp (W.w i ((ρ + u₀ + u) / 2 - 1)) / sqrt (m : ℝ)
    have hL_nn : ∀ i u, 0 ≤ Llo i u := fun _ _ => by positivity
    have hL_cont : ∀ i, Continuous (Llo i) := fun i =>
      (continuous_exp.comp ((W.smooth i).continuous.comp
        ((((continuous_const.add continuous_const).add continuous_id).div_const 2).sub
          continuous_const))).div_const _
    have hsub : {q : WarpedSpace W | q.coords.ofLp 0 ∈ Icc (u₀ - ρ + 2) (u₀ + ρ - 2) ∧
        ∀ i : Fin m, |q.coords.ofLp i.succ - v₀ i| ≤ Llo i (q.coords.ofLp 0)} ⊆
        Metric.ball x ρ := by
      rintro q ⟨⟨hu1, hu2⟩, hv⟩
      rw [mem_ball, dist_comm]
      let u : ℝ := q.coords.ofLp 0
      let U : ℝ := (ρ + u₀ + u) / 2 - 1
      have hxU : u₀ ≤ U := by dsimp [U, u] at *; linarith
      have hqU : u ≤ U := by dsimp [U, u] at *; linarith
      have hbr := wBridge W x q (U := U) hxU hqU
      have hsum : ∑ i : Fin m, exp (-2 * W.w i U) * (q.coords.ofLp i.succ - v₀ i) ^ 2 ≤ 1 := by
        calc ∑ i : Fin m, exp (-2 * W.w i U) * (q.coords.ofLp i.succ - v₀ i) ^ 2
            ≤ ∑ i : Fin m, exp (-2 * W.w i U) * (Llo i u) ^ 2 := sum_le_sum fun i _ => mul_le_l
                (sq_abs (q.coords.ofLp i.succ - v₀ i) ▸
                  pow_le_pow_left₀ (abs_nonneg _) (hv i) 2) (exp_pos _).le
          _ = ∑ _i : Fin m, (1 / (m : ℝ)) := sum_congr rfl fun i _ => by
              dsimp [Llo, U]
              rw [div_pow, sq_sqrt hmrp.le, ← exp_nat_mul, mul_div_assoc', ← exp_add]
              have h0 : -2 * W.w i ((ρ + u₀ + u) / 2 - 1) +
                  (2 : ℕ) * W.w i ((ρ + u₀ + u) / 2 - 1) = 0 := by push_cast; ring
              rw [h0, exp_zero]
          _ = 1 := by simp [hmrp.ne']
      have hsq1 := Real.sqrt_le_one.mpr hsum
      have h2U : 2 * U - u₀ - u = ρ - 2 := by dsimp [U]; ring
      linarith
    have hmeas_le := measure_mono (μ := warpedVolume W) hsub
    rw [wVol_box W v₀ hL_nn hL_cont] at hmeas_le
    have hreal : (∫ u in Icc (u₀ - ρ + 2) (u₀ + ρ - 2),
        (∏ i : Fin m, (2 * Llo i u)) * exp (-∑ i : Fin m, W.w i u)) ≤
        ballVolume (warpedVolume W) x ρ := by
      have hnn : 0 ≤ ∫ u in Icc (u₀ - ρ + 2) (u₀ + ρ - 2),
          (∏ i : Fin m, (2 * Llo i u)) * exp (-∑ i : Fin m, W.w i u) :=
        setIntegral_nonneg measurableSet_Icc fun u _ =>
          mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg zero_le_two (hL_nn i u))
            (exp_pos _).le
      simpa [ballVolume, toReal_ofReal hnn] using toReal_mono hfin.ne hmeas_le
    refine le_trans ?_ hreal
    rw [← integral_const_mul]
    have hct1 : Continuous (fun u : ℝ => (2 * exp (-a) / sqrt (m : ℝ)) ^ m *
        exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u))) :=
      continuous_const.mul (wKer_cont W _ _)
    have hct2 : Continuous (fun u : ℝ =>
        (∏ i : Fin m, (2 * Llo i u)) * exp (-∑ i : Fin m, W.w i u)) :=
      (continuous_finsetProd _ fun i _ => continuous_const.mul (hL_cont i)).mul
        (continuous_exp.comp (continuous_finsetSum _ fun i _ => (W.smooth i).continuous).neg)
    refine setIntegral_mono_on (hct1.continuousOn.integrableOn_compact isCompact_Icc)
      (hct2.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc fun u _ => ?_
    have hprod_le : (2 * exp (-a) / sqrt (m : ℝ)) ^ m *
        exp (∑ i : Fin m, W.w i ((ρ + u₀ + u) / 2)) ≤ ∏ i : Fin m, (2 * Llo i u) := by
      have hpow : (2 * exp (-a) / sqrt (m : ℝ)) ^ m =
          ∏ _i : Fin m, (2 * exp (-a) / sqrt (m : ℝ)) := by
        rw [prod_const, card_univ, card_fin]
      rw [hpow, Real.exp_sum, ← prod_mul_distrib]
      refine prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
      dsimp [Llo]
      have hw : W.w i ((ρ + u₀ + u) / 2) - a ≤ W.w i ((ρ + u₀ + u) / 2 - 1) := by
        have hm1 := wSub_le (W.smooth i) (hwa i)
          (by linarith : (ρ + u₀ + u) / 2 - 1 ≤ (ρ + u₀ + u) / 2)
        linarith
      calc 2 * exp (-a) / sqrt (m : ℝ) * exp (W.w i ((ρ + u₀ + u) / 2))
          = 2 * (exp (W.w i ((ρ + u₀ + u) / 2) - a) / sqrt (m : ℝ)) := by
            rw [sub_eq_add_neg, exp_add]; ring
        _ ≤ 2 * (exp (W.w i ((ρ + u₀ + u) / 2 - 1)) / sqrt (m : ℝ)) :=
            mul_le_l (div_le_r (exp_le_exp.mpr hw) hsqrt_pos.le) zero_le_two
    have hspl : exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u)) =
        exp (∑ i : Fin m, W.w i ((ρ + u₀ + u) / 2)) * exp (-∑ i : Fin m, W.w i u) := by
      rw [← exp_add, ← sub_eq_add_neg, ← sum_sub_distrib]
    rw [hspl, ← mul_assoc]; exact mul_le_r hprod_le (exp_pos _).le
  · -- Upper fibered box containing `Metric.ball x ρ`.
    let Lhi : Fin m → ℝ → ℝ := fun i u => layerConst b * exp (W.w i ((ρ + u₀ + u) / 2))
    have hL_nn : ∀ i u, 0 ≤ Lhi i u := fun _ _ => mul_nonneg (lC_pos hb).le (exp_pos _).le
    have hL_cont : ∀ i, Continuous (Lhi i) := fun i =>
      continuous_const.mul (continuous_exp.comp ((W.smooth i).continuous.comp
        (((continuous_const.add continuous_const).add continuous_id).div_const 2)))
    have hsub : Metric.ball x ρ ⊆ {q : WarpedSpace W | q.coords.ofLp 0 ∈ Icc (u₀ - ρ) (u₀ + ρ) ∧
        ∀ i : Fin m, |q.coords.ofLp i.succ - v₀ i| ≤ Lhi i (q.coords.ofLp 0)} := by
      intro q hq
      have hd : dist x q < ρ := mem_ball'.mp hq
      have hd0 : |q.coords.ofLp 0 - u₀| ≤ ρ := (wCoord0_le W x q).trans hd.le
      refine ⟨⟨by linarith [(abs_le.mp hd0).1], by linarith [(abs_le.mp hd0).2]⟩, fun i => ?_⟩
      have hle := wCoord_le W hb hwb x q i
      have harg : (dist x q + u₀ + q.coords.ofLp 0) / 2 ≤ (ρ + u₀ + q.coords.ofLp 0) / 2 := by
        linarith
      have hwmono : W.w i ((dist x q + u₀ + q.coords.ofLp 0) / 2) ≤
          W.w i ((ρ + u₀ + q.coords.ofLp 0) / 2) := by
        have hm1 := wSub_ge (W.smooth i) (hwb i) harg
        linarith [mul_nonneg hb.le (sub_nonneg.mpr harg)]
      exact hle.trans (mul_le_l (exp_le_exp.mpr hwmono) (lC_pos hb).le)
    have hmeas_le := measure_mono (μ := warpedVolume W) hsub
    rw [wVol_box W v₀ hL_nn hL_cont] at hmeas_le
    have hid : ∀ u : ℝ, (∏ i : Fin m, (2 * Lhi i u)) * exp (-∑ i : Fin m, W.w i u) =
        (2 * layerConst b) ^ m *
          exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u)) := fun u => by
      have hp : ∏ i : Fin m, (2 * Lhi i u) =
          (2 * layerConst b) ^ m * exp (∑ i : Fin m, W.w i ((ρ + u₀ + u) / 2)) := by
        dsimp [Lhi]
        simp_rw [← mul_assoc]
        rw [prod_mul_distrib, prod_const, card_univ, card_fin, Real.exp_sum]
      rw [hp, mul_assoc, ← exp_add, ← sub_eq_add_neg, ← sum_sub_distrib]
    simp_rw [hid, integral_const_mul] at hmeas_le
    have hnn : 0 ≤ (2 * layerConst b) ^ m * ∫ u in Icc (u₀ - ρ) (u₀ + ρ),
        exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u)) :=
      mul_nonneg (pow_nonneg (mul_nonneg zero_le_two (lC_pos hb).le) m)
        (setIntegral_nonneg measurableSet_Icc fun _ _ => (exp_pos _).le)
    exact (toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq (toReal_ofReal hnn)

end WarpedManifold

/-! ### Section 4: Sharp `1/4`-pinching dichotomy and finitely generated counterexamples -/

/-! #### Unified smooth multi-scale pinched warping profile via `Real.smoothTransition` -/
private lemma exists_smoothTransition_deriv_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ,
      0 ≤ deriv Real.smoothTransition t ∧ deriv Real.smoothTransition t ≤ M := by
  have hct : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨tm, _, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hct.continuousOn
  refine ⟨max 1 (deriv Real.smoothTransition tm), le_max_left _ _, fun t => ?_⟩
  have hnn : 0 ≤ deriv Real.smoothTransition t := Real.smoothTransition.monotone.deriv_nonneg
  refine ⟨hnn, ?_⟩
  by_cases ht0 : t < 0
  · have hzero : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht0) fun s hs =>
        Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    rw [hzero.deriv_eq, deriv_const]; exact le_trans zero_le_one (le_max_left _ _)
  · by_cases ht1 : 1 < t
    · have hone : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun s hs =>
          Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [hone.deriv_eq, deriv_const]; exact le_trans zero_le_one (le_max_left _ _)
    · exact (hmax ⟨le_of_not_gt ht0, le_of_not_gt ht1⟩).trans (le_max_right _ _)
private noncomputable def msSlopeBound : ℝ := Classical.choose exists_smoothTransition_deriv_bound
private lemma msSlopeBound_ge_one : 1 ≤ msSlopeBound :=
  (Classical.choose_spec exists_smoothTransition_deriv_bound).1
private lemma smoothTransition_deriv_bounds (t : ℝ) :
    0 ≤ deriv Real.smoothTransition t ∧ deriv Real.smoothTransition t ≤ msSlopeBound :=
  (Classical.choose_spec exists_smoothTransition_deriv_bound).2 t
private structure MSParams where
  a : ℝ
  L : ℝ
  η : ℝ
  ha : 1 < a
  hL : 0 < L
  hη0 : 0 < η
  hη1 : η ≤ 1 / 2

namespace MSParams
private noncomputable def T (P : MSParams) : ℝ := (P.a - 1) * msSlopeBound / P.η
private noncomputable def c0 (P : MSParams) : ℝ := 1 / sqrt (1 - P.η)
private lemma T_pos (P : MSParams) : 0 < P.T := by
  have := sub_pos.mpr P.ha; have := P.hη0; have := msSlopeBound_ge_one
  unfold T; positivity
private lemma c0_sq (P : MSParams) : P.c0 ^ 2 = 1 / (1 - P.η) := by
  unfold c0
  rw [div_pow, one_pow, sq_sqrt (by linarith [P.hη1])]
private lemma one_le_c0 (P : MSParams) : 1 ≤ P.c0 := by
  unfold c0
  rw [one_le_div (sqrt_pos.mpr (by linarith [P.hη1]))]
  exact Real.sqrt_le_one.mpr (by linarith [P.hη0])
private lemma c0_le_sq (P : MSParams) : P.c0 ≤ P.c0 ^ 2 := by nlinarith [P.one_le_c0]
private noncomputable def R (P : MSParams) : ℕ → ℝ
  | 0 => max 100 (20 * P.T)
  | k + 1 => 20 * P.a * ((1 + P.L) * R P k + 2 * P.T)
private noncomputable def x0 (P : MSParams) (k : ℕ) : ℝ := P.R k
private noncomputable def x1 (P : MSParams) (k : ℕ) : ℝ := P.R k + P.T
private noncomputable def x2 (P : MSParams) (k : ℕ) : ℝ := (1 + P.L) * P.R k + P.T
private noncomputable def x3 (P : MSParams) (k : ℕ) : ℝ := (1 + P.L) * P.R k + 2 * P.T
private lemma R_pos (P : MSParams) : ∀ k : ℕ, 100 ≤ P.R k
  | 0 => le_max_left _ _
  | k + 1 => by
    have hk := R_pos P k
    have hT := P.T_pos
    have hL := P.hL
    have ha := P.ha
    have h1 : P.R k ≤ (1 + P.L) * P.R k + 2 * P.T := by nlinarith
    have h2 : 20 * P.R k ≤ 20 * P.a * ((1 + P.L) * P.R k + 2 * P.T) := by nlinarith
    change 100 ≤ 20 * P.a * ((1 + P.L) * P.R k + 2 * P.T); linarith
private lemma R_ge_pow (P : MSParams) : ∀ k : ℕ, 100 * (20 : ℝ) ^ k ≤ P.R k
  | 0 => by simpa using P.R_pos 0
  | k + 1 => by
    have hk := R_ge_pow P k
    have hRp : 0 < P.R k := lt_of_lt_of_le (by norm_num) (P.R_pos k)
    have h1 : P.R k ≤ (1 + P.L) * P.R k + 2 * P.T := by nlinarith [P.hL, P.T_pos]
    change 100 * (20 : ℝ) ^ (k + 1) ≤ 20 * P.a * ((1 + P.L) * P.R k + 2 * P.T); rw [pow_succ]
    nlinarith [P.ha]
private lemma R_tendsto (P : MSParams) : Tendsto P.R atTop atTop := tendsto_atTop_mono P.R_ge_pow
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 20)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 100))
private lemma stage_order (P : MSParams) (k : ℕ) :
    P.x0 k < P.x1 k ∧ P.x1 k < P.x2 k ∧ P.x2 k < P.x3 k ∧
      20 * P.a * P.x3 k = P.x0 (k + 1) ∧ P.x3 k < P.x0 (k + 1) := by
  have hR := P.R_pos k
  have hT := P.T_pos
  have hL := P.hL
  have ha := P.ha
  refine ⟨by dsimp [x0, x1]; linarith, by dsimp [x1, x2]; nlinarith,
    by dsimp [x2, x3]; linarith, rfl, ?_⟩
  have hx3 : 0 < P.x3 k := by dsimp [x3]; nlinarith
  change P.x3 k < 20 * P.a * P.x3 k; nlinarith
private lemma x0_strictMono (P : MSParams) : StrictMono P.x0 := strictMono_nat_of_lt_succ fun k =>
    ((P.stage_order k).1.trans (P.stage_order k).2.1).trans
      ((P.stage_order k).2.2.1.trans (P.stage_order k).2.2.2.2)
private noncomputable def bump (P : MSParams) (k : ℕ) (u : ℝ) : ℝ :=
  (P.a - 1) * Real.smoothTransition ((u - P.x0 k) / P.T) *
    Real.smoothTransition ((P.x3 k - u) / P.T)
private lemma bump_contDiff (P : MSParams) (k : ℕ) : ContDiff ℝ ∞ (P.bump k) :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const P.T))).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const P.T))
private lemma bump_zero_of_le (P : MSParams) (k : ℕ) {u : ℝ} (hu : u ≤ P.x0 k) :
    P.bump k u = 0 := by
  unfold bump
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) P.T_pos.le)]
  ring
private lemma bump_zero_of_ge (P : MSParams) (k : ℕ) {u : ℝ} (hu : P.x3 k ≤ u) :
    P.bump k u = 0 := by
  unfold bump
  have hz : Real.smoothTransition ((P.x3 k - u) / P.T) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) P.T_pos.le)
  rw [hz, mul_zero]
private lemma bump_eq_on_plateau (P : MSParams) (k : ℕ) {u : ℝ} (h1 : P.x1 k ≤ u)
    (h2 : u ≤ P.x2 k) :
    P.bump k u = P.a - 1 := by
  have hT := P.T_pos
  unfold bump
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hT).mpr (by dsimp [x0, x1] at *; linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hT).mpr (by dsimp [x2, x3] at *; linarith))]
  ring
private lemma bump_bounds (P : MSParams) (k : ℕ) (u : ℝ) :
    0 ≤ P.bump k u ∧ P.bump k u ≤ P.a - 1 := by
  have ha : 0 ≤ P.a - 1 := (sub_pos.mpr P.ha).le
  have hs1 := Real.smoothTransition.nonneg ((u - P.x0 k) / P.T)
  have hs2 := Real.smoothTransition.nonneg ((P.x3 k - u) / P.T)
  have hl1 := Real.smoothTransition.le_one ((u - P.x0 k) / P.T)
  have hl2 := Real.smoothTransition.le_one ((P.x3 k - u) / P.T)
  refine ⟨by unfold bump; positivity, ?_⟩
  unfold bump
  have hprod : Real.smoothTransition ((u - P.x0 k) / P.T) *
      Real.smoothTransition ((P.x3 k - u) / P.T) ≤ 1 :=
    mul_le_one₀ hl1 hs2 hl2
  calc (P.a - 1) * Real.smoothTransition ((u - P.x0 k) / P.T) *
          Real.smoothTransition ((P.x3 k - u) / P.T)
      = (P.a - 1) * (Real.smoothTransition ((u - P.x0 k) / P.T) *
          Real.smoothTransition ((P.x3 k - u) / P.T)) := mul_assoc _ _ _
    _ ≤ (P.a - 1) * 1 := mul_le_l hprod ha
    _ = P.a - 1 := mul_one _
private lemma bump_abs_deriv_le (P : MSParams) (k : ℕ) (u : ℝ) : |deriv (P.bump k) u| ≤ P.η := by
  have hT := P.T_pos
  have hord := P.stage_order k
  have ha : 0 < P.a - 1 := sub_pos.mpr P.ha
  have hratio : (P.a - 1) * msSlopeBound / P.T = P.η := by
    unfold T
    have hM : 0 < msSlopeBound := lt_of_lt_of_le zero_lt_one msSlopeBound_ge_one
    have hη := P.hη0
    field_simp [ha.ne', hM.ne', hη.ne']
  by_cases hu : u < P.x2 k
  · -- Near `u`, the second factor is identically `1`.
    have heq : P.bump k =ᶠ[𝓝 u] fun s => (P.a - 1) * Real.smoothTransition ((s - P.x0 k) / P.T) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu) fun s hs => by
        unfold bump
        have hlt_s : s < P.x2 k := hs
        have h2s : Real.smoothTransition ((P.x3 k - s) / P.T) = 1 :=
          Real.smoothTransition.one_of_one_le
            ((one_le_div hT).mpr (by dsimp [x2, x3] at hlt_s ⊢; linarith))
        rw [h2s, mul_one]
    have hhd : HasDerivAt (fun s => (P.a - 1) * Real.smoothTransition ((s - P.x0 k) / P.T))
        ((P.a - 1) * (deriv Real.smoothTransition ((u - P.x0 k) / P.T) * (1 / P.T))) u := by
      have h1 : HasDerivAt (fun s => (s - P.x0 k) / P.T) (1 / P.T) u :=
        ((hasDerivAt_id u).sub_const (P.x0 k)).div_const P.T
      have h2 := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        ((u - P.x0 k) / P.T) |>.hasDerivAt
      exact (h2.comp u h1).const_mul (P.a - 1)
    rw [heq.deriv_eq, hhd.deriv]
    have hdb := smoothTransition_deriv_bounds ((u - P.x0 k) / P.T)
    rw [abs_of_nonneg (mul_nonneg ha.le (mul_nonneg hdb.1 (by positivity))), ← hratio]
    calc (P.a - 1) * (deriv Real.smoothTransition ((u - P.x0 k) / P.T) * (1 / P.T))
        = (P.a - 1) * deriv Real.smoothTransition ((u - P.x0 k) / P.T) / P.T := by ring
      _ ≤ (P.a - 1) * msSlopeBound / P.T :=
          div_le_r (mul_le_l hdb.2 ha.le) hT.le
  · -- Here `P.x1 k < P.x2 k ≤ u`, so near `u` the first factor is identically `1`.
    have hu' : P.x1 k < u := lt_of_lt_of_le hord.2.1 (le_of_not_gt hu)
    have heq : P.bump k =ᶠ[𝓝 u] fun s => (P.a - 1) * Real.smoothTransition ((P.x3 k - s) / P.T) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu') fun s hs => by
        unfold bump
        have hgt_s : P.x1 k < s := hs
        have h1s : Real.smoothTransition ((s - P.x0 k) / P.T) = 1 :=
          Real.smoothTransition.one_of_one_le
            ((one_le_div hT).mpr (by dsimp [x0, x1] at hgt_s ⊢; linarith))
        rw [h1s, mul_one]
    have hhd : HasDerivAt (fun s => (P.a - 1) * Real.smoothTransition ((P.x3 k - s) / P.T))
        ((P.a - 1) * (deriv Real.smoothTransition ((P.x3 k - u) / P.T) * (-1 / P.T))) u := by
      have h1 : HasDerivAt (fun s => (P.x3 k - s) / P.T) (-1 / P.T) u := by
        have h0 := ((hasDerivAt_const u (P.x3 k)).sub (hasDerivAt_id u)).div_const P.T
        exact h0.congr_deriv (by ring)
      have h2 := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        ((P.x3 k - u) / P.T) |>.hasDerivAt
      exact (h2.comp u h1).const_mul (P.a - 1)
    rw [heq.deriv_eq, hhd.deriv]
    have hdb := smoothTransition_deriv_bounds ((P.x3 k - u) / P.T)
    have hval : |(P.a - 1) * (deriv Real.smoothTransition ((P.x3 k - u) / P.T) * (-1 / P.T))| =
        (P.a - 1) * deriv Real.smoothTransition ((P.x3 k - u) / P.T) / P.T := by
      rw [show (P.a - 1) * (deriv Real.smoothTransition ((P.x3 k - u) / P.T) * (-1 / P.T)) =
        -((P.a - 1) * deriv Real.smoothTransition ((P.x3 k - u) / P.T) / P.T) by ring,
        abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg ha.le hdb.1) hT.le)]
    rw [hval, ← hratio]; exact div_le_r (mul_le_l hdb.2 ha.le) hT.le
private noncomputable def Phi (P : MSParams) (u : ℝ) : ℝ := 1 + ∑' k : ℕ, P.bump k u
private lemma Phi_eq_sum_of_le (P : MSParams) (K : ℕ) {u : ℝ} (hu : u ≤ P.x0 K) :
    P.Phi u = 1 + ∑ k ∈ Finset.range K, P.bump k u := by
  unfold Phi
  congr 1
  refine tsum_eq_sum fun k hk => P.bump_zero_of_le k ?_
  have hge : K ≤ k := not_lt.mp (mem_range.not.mp hk)
  exact hu.trans (P.x0_strictMono.monotone hge)
private lemma Phi_eq_one_plus_bump (P : MSParams) (k : ℕ) {u : ℝ}
    (h1 : (if k = 0 then u ≤ P.x0 1 else P.x3 (k - 1) ≤ u ∧ u ≤ P.x0 (k + 1))) :
    P.Phi u = 1 + P.bump k u := by
  have hu_hi : u ≤ P.x0 (k + 1) := by
    by_cases hk : k = 0
    · subst hk; simpa using h1
    · simp only [hk, ↓reduceIte] at h1; exact h1.2
  rw [P.Phi_eq_sum_of_le (k + 1) hu_hi]
  congr 1
  refine sum_eq_single k (fun j hj hjk => ?_)
    (fun hk => (hk (mem_range.mpr (Nat.lt_succ_self k))).elim)
  have hlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hj)) hjk
  have hk_ne : k ≠ 0 := by omega
  simp only [hk_ne, ↓reduceIte] at h1
  have hjle : P.x3 j ≤ P.x3 (k - 1) := by
    have hle : j ≤ k - 1 := by omega
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · exact le_rfl
    · have h1' : j + 1 ≤ k - 1 := hlt'
      exact (P.stage_order j).2.2.2.2.le.trans ((P.x0_strictMono.monotone h1').trans
          (((P.stage_order (k - 1)).1.trans (P.stage_order (k - 1)).2.1).trans
            (P.stage_order (k - 1)).2.2.1).le)
  exact P.bump_zero_of_ge j (hjle.trans h1.1)
private lemma Phi_contDiff (P : MSParams) : ContDiff ℝ ∞ P.Phi := by
  rw [contDiff_iff_contDiffAt]
  intro u
  obtain ⟨K, hK⟩ := (tendsto_atTop.mp P.R_tendsto (u + 1)).exists
  have hlt : u < P.x0 K := by change u < P.R K; linarith
  have heq : P.Phi =ᶠ[𝓝 u] fun s => 1 + ∑ k ∈ Finset.range K, P.bump k s :=
    Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => P.Phi_eq_sum_of_le K hs.le
  have hsum : ContDiff ℝ ∞ (fun s => 1 + ∑ k ∈ Finset.range K, P.bump k s) :=
    contDiff_const.add (ContDiff.sum fun k _ => P.bump_contDiff k)
  exact hsum.contDiffAt.congr_of_eventuallyEq heq
private lemma Phi_of_le_x0_zero (P : MSParams) {u : ℝ} (hu : u ≤ P.x0 0) : P.Phi u = 1 := by
  simpa using P.Phi_eq_sum_of_le 0 hu
private lemma Phi_eq_one_between (P : MSParams) (k : ℕ) {u : ℝ} (h1 : P.x3 k ≤ u)
    (h2 : u ≤ P.x0 (k + 1)) :
    P.Phi u = 1 := by
  rw [P.Phi_eq_one_plus_bump k (by
    by_cases hk : k = 0
    · subst hk; simpa using h2
    · simp only [hk, ↓reduceIte]
      have hprev : P.x3 (k - 1) ≤ P.x3 k := by
        have hs : k - 1 + 1 = k := by omega
        have ho := P.stage_order (k - 1)
        have ho' := P.stage_order k
        rw [hs] at ho; linarith [ho.2.2.2.2, ho'.1, ho'.2.1, ho'.2.2.1]
      exact ⟨hprev.trans h1, h2⟩), P.bump_zero_of_ge k h1, add_zero]
private lemma Phi_eq_a_on_plateau (P : MSParams) (k : ℕ) {u : ℝ} (h1 : P.x1 k ≤ u)
    (h2 : u ≤ P.x2 k) :
    P.Phi u = P.a := by
  have ho := P.stage_order k
  rw [P.Phi_eq_one_plus_bump k (by
    by_cases hk : k = 0
    · subst hk; simp; linarith [ho.2.2.1, ho.2.2.2.2]
    · simp only [hk, ↓reduceIte]
      have hs : k - 1 + 1 = k := by omega
      have hop := P.stage_order (k - 1)
      rw [hs] at hop
      exact ⟨by linarith [hop.2.2.2.2, ho.1], by linarith [ho.2.2.1, ho.2.2.2.2]⟩),
    P.bump_eq_on_plateau k h1 h2]
  ring
private lemma Phi_local_single (P : MSParams) (u : ℝ) :
    ∃ k : ℕ, P.Phi =ᶠ[𝓝 u] fun s => 1 + P.bump k s := by
  by_cases h0 : u < P.x0 1
  · refine ⟨0, Filter.eventually_of_mem (Iio_mem_nhds h0) fun s hs => ?_⟩
    exact P.Phi_eq_one_plus_bump 0 (by simpa using hs.le)
  · obtain ⟨K, hK⟩ := (tendsto_atTop.mp P.R_tendsto (u + 1)).exists
    have hex : ∃ k : ℕ, u < P.x0 (k + 1) :=
      ⟨K, lt_of_lt_of_le (by change u < P.R K; linarith) (P.x0_strictMono (Nat.lt_succ_self K)).le⟩
    let k : ℕ := Nat.find hex
    have hk_hi : u < P.x0 (k + 1) := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      rw [hkz] at hk_hi; exact h0 hk_hi
    have hk_lo : P.x0 k ≤ u := le_of_not_gt fun hlt => by
      have hmin : ¬ u < P.x0 (k - 1 + 1) := Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one)
      rw [Nat.sub_add_cancel hk_pos] at hmin
      exact hmin hlt
    have hprev : P.x3 (k - 1) < P.x0 k := by
      have ho := (P.stage_order (k - 1)).2.2.2.2
      rwa [Nat.sub_add_cancel hk_pos] at ho
    have hk_ne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk_pos
    refine ⟨k, Filter.eventually_of_mem (Ioo_mem_nhds (lt_of_lt_of_le hprev hk_lo) hk_hi)
      fun s hs => P.Phi_eq_one_plus_bump k (by simp [hk_ne, hs.1.le, hs.2.le])⟩
private lemma Phi_bounds (P : MSParams) (u : ℝ) : 1 ≤ P.Phi u ∧ P.Phi u ≤ P.a := by
  obtain ⟨k, hk⟩ := P.Phi_local_single u
  have hb := P.bump_bounds k u
  rw [hk.self_of_nhds]
  exact ⟨by linarith, by linarith⟩
private lemma Phi_abs_deriv_le (P : MSParams) (u : ℝ) : |deriv P.Phi u| ≤ P.η := by
  obtain ⟨k, hk⟩ := P.Phi_local_single u
  have hd : deriv (fun s => 1 + P.bump k s) u = deriv (P.bump k) u :=
    (((P.bump_contDiff k).differentiable (by simp) u).hasDerivAt.const_add 1).deriv
  rw [hk.deriv_eq, hd]; exact P.bump_abs_deriv_le k u
private noncomputable def Psi (P : MSParams) (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, P.Phi t
private noncomputable def psi (P : MSParams) (u : ℝ) : ℝ := P.c0 * P.Psi u
private lemma Psi_hasDerivAt (P : MSParams) (u : ℝ) : HasDerivAt P.Psi (P.Phi u) u :=
  intervalIntegral.integral_hasDerivAt_right (P.Phi_contDiff.continuous.intervalIntegrable 0 u)
    (P.Phi_contDiff.continuous.stronglyMeasurableAtFilter volume (𝓝 u))
    P.Phi_contDiff.continuous.continuousAt
private lemma Psi_deriv (P : MSParams) : deriv P.Psi = P.Phi :=
  funext fun u => (P.Psi_hasDerivAt u).deriv
private lemma Psi_contDiff (P : MSParams) : ContDiff ℝ ∞ P.Psi := by
  have hdiff : Differentiable ℝ P.Psi := fun u => (P.Psi_hasDerivAt u).differentiableAt
  refine contDiff_infty.mpr fun n => ?_
  induction n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ n _ =>
    exact (contDiff_succ_iff_deriv (n := (n : ℕ∞))).mpr
      ⟨hdiff, by simp, P.Psi_deriv.symm ▸ P.Phi_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)⟩
private lemma psi_contDiff (P : MSParams) : ContDiff ℝ ∞ P.psi := contDiff_const.mul P.Psi_contDiff
private lemma psi_deriv (P : MSParams) (u : ℝ) : deriv P.psi u = P.c0 * P.Phi u :=
  ((P.Psi_hasDerivAt u).const_mul P.c0).deriv
private lemma psi_db (P : MSParams) (u : ℝ) :
    P.c0 ≤ deriv P.psi u ∧ deriv P.psi u ≤ P.c0 * P.a := by
  rw [P.psi_deriv]
  have hc0 : 0 < P.c0 := lt_of_lt_of_le zero_lt_one P.one_le_c0
  exact ⟨by nlinarith [(P.Phi_bounds u).1], by nlinarith [(P.Phi_bounds u).2]⟩
private lemma psi_rc (P : MSParams) (u : ℝ) :
    -(P.a ^ 2 + P.η) / (1 - P.η) ≤ deriv (deriv P.psi) u - deriv P.psi u ^ 2 ∧
      deriv (deriv P.psi) u - deriv P.psi u ^ 2 ≤ -1 := by
  have hd : deriv P.psi = fun s => P.c0 * P.Phi s := funext P.psi_deriv
  have hd2 : deriv (deriv P.psi) u = P.c0 * deriv P.Phi u := by
    rw [hd]
    exact (((P.Phi_contDiff.differentiable (by simp) u).hasDerivAt).const_mul P.c0).deriv
  rw [hd2, P.psi_deriv]
  have hc0 : 1 ≤ P.c0 := P.one_le_c0
  have hc0sq := P.c0_sq
  have hcsq := P.c0_le_sq
  have hpb := P.Phi_bounds u
  have hdb := abs_le.mp (P.Phi_abs_deriv_le u)
  have hη : 0 < 1 - P.η := by linarith [P.hη1]
  have hphi2_lo : 1 ≤ P.Phi u ^ 2 := by nlinarith [hpb.1]
  have hphi2_hi : P.Phi u ^ 2 ≤ P.a ^ 2 := by nlinarith [hpb.1, hpb.2]
  constructor
  · have h1 : -P.c0 ^ 2 * (P.a ^ 2 + P.η) ≤ P.c0 * deriv P.Phi u - (P.c0 * P.Phi u) ^ 2 := by
      have hA : -P.c0 ^ 2 * P.η ≤ P.c0 * deriv P.Phi u := by
        calc -P.c0 ^ 2 * P.η ≤ -P.c0 * P.η := by nlinarith [P.hη0]
          _ ≤ P.c0 * deriv P.Phi u := by nlinarith [hdb.1]
      have hB : (P.c0 * P.Phi u) ^ 2 ≤ P.c0 ^ 2 * P.a ^ 2 := by
        rw [mul_pow]; exact mul_le_l hphi2_hi (sq_nonneg _)
      linarith
    have heq : -P.c0 ^ 2 * (P.a ^ 2 + P.η) = -(P.a ^ 2 + P.η) / (1 - P.η) := by
      rw [neg_mul, hc0sq]; ring
    linarith
  · have h1 : P.c0 * deriv P.Phi u - (P.c0 * P.Phi u) ^ 2 ≤ P.c0 ^ 2 * (P.η - 1) := by
      have hA : P.c0 * deriv P.Phi u ≤ P.c0 ^ 2 * P.η := by nlinarith [hdb.2, P.hη0]
      have hB : P.c0 ^ 2 ≤ (P.c0 * P.Phi u) ^ 2 := by nlinarith [hphi2_lo]
      linarith
    have heq : P.c0 ^ 2 * (P.η - 1) = -1 := by rw [hc0sq]; field_simp [hη.ne']; ring
    linarith
private lemma Psi_sub (P : MSParams) (u v : ℝ) : P.Psi v - P.Psi u = ∫ t in u..v, P.Phi t := by
  unfold Psi
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (P.Phi_contDiff.continuous.intervalIntegrable 0 u)
    (P.Phi_contDiff.continuous.intervalIntegrable u v)]
  ring
private lemma Psi_sb (P : MSParams) {u v : ℝ} (huv : u ≤ v) :
    v - u ≤ P.Psi v - P.Psi u ∧ P.Psi v - P.Psi u ≤ P.a * (v - u) :=
  ⟨by
      have h := wSub_ge P.Psi_contDiff (fun t => by
        rw [P.Psi_deriv]; exact (P.Phi_bounds t).1) huv
      linarith,
   wSub_le P.Psi_contDiff (fun t => by
        rw [P.Psi_deriv]; exact (P.Phi_bounds t).2) huv⟩
private lemma Psi_of_nonpos (P : MSParams) {u : ℝ} (hu : u ≤ 0) : P.Psi u = u := by
  have hx0 : 0 ≤ P.x0 0 := le_trans (by norm_num) (P.R_pos 0)
  unfold Psi
  have hcon : ∫ t in u..(0 : ℝ), P.Phi t = ∫ _t in u..(0 : ℝ), (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hu] at ht; exact P.Phi_of_le_x0_zero (ht.2.trans hx0)
  rw [intervalIntegral.integral_symm, hcon, intervalIntegral.integral_const, smul_eq_mul]; ring
private lemma Psi_ge_id (P : MSParams) (u : ℝ) : u ≤ P.Psi u := by
  rcases le_total u 0 with hu | hu
  · exact (P.Psi_of_nonpos hu).symm.le
  · have h := (P.Psi_sb hu).1
    have h0 : P.Psi 0 = 0 := P.Psi_of_nonpos le_rfl
    linarith
private lemma Psi_x0_le (P : MSParams) : ∀ k : ℕ, P.Psi (P.x0 k) ≤ (17 / 16 : ℝ) * P.x0 k
  | 0 => by
    have hx0 : 0 ≤ P.x0 0 := le_trans (by norm_num) (P.R_pos 0)
    have heq : P.Psi (P.x0 0) = P.x0 0 := by
      unfold Psi
      have hcon : ∫ t in (0 : ℝ)..P.x0 0, P.Phi t = ∫ _t in (0 : ℝ)..P.x0 0, (1 : ℝ) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le hx0] at ht; exact P.Phi_of_le_x0_zero ht.2
      rw [hcon, intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  | k + 1 => by
    have ih := Psi_x0_le P k
    have ho := P.stage_order k
    have hx0_pos : 0 < P.x0 k := lt_of_lt_of_le (by norm_num) (P.R_pos k)
    have hx0_x3 : P.x0 k ≤ P.x3 k := ((ho.1.trans ho.2.1).trans ho.2.2.1).le
    have h1 : P.Psi (P.x3 k) - P.Psi (P.x0 k) ≤ P.a * (P.x3 k - P.x0 k) := (P.Psi_sb hx0_x3).2
    have h2 : P.Psi (P.x0 (k + 1)) - P.Psi (P.x3 k) = P.x0 (k + 1) - P.x3 k := by
      have hcon : ∫ t in P.x3 k..P.x0 (k + 1), P.Phi t = ∫ _t in P.x3 k..P.x0 (k + 1), (1 : ℝ) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le ho.2.2.2.2.le] at ht; exact P.Phi_eq_one_between k ht.1 ht.2
      rw [P.Psi_sub, hcon, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hrel : 20 * P.a * P.x3 k = P.x0 (k + 1) := ho.2.2.2.1
    have ha := P.ha
    have hx3_pos : 0 < P.x3 k := lt_of_lt_of_le hx0_pos hx0_x3
    have hax : P.a * P.x3 k = P.x0 (k + 1) / 20 := by linarith
    have hx0_le : P.x0 k ≤ P.x3 k := hx0_x3
    nlinarith
private lemma Psi_plateau_sub (P : MSParams) (k : ℕ) {u v : ℝ}
    (h1 : P.x1 k ≤ u) (huv : u ≤ v) (h2 : v ≤ P.x2 k) :
    P.Psi v - P.Psi u = P.a * (v - u) := by
  have hcon : ∫ t in u..v, P.Phi t = ∫ _t in u..v, P.a :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le huv] at ht; exact P.Phi_eq_a_on_plateau k (h1.trans ht.1) (ht.2.trans h2)
  rw [P.Psi_sub, hcon, intervalIntegral.integral_const, smul_eq_mul]; ring
private lemma Psi_pk (P : MSParams) (k : ℕ) {u : ℝ} (hu_top : u ≤ P.x0 (k + 1)) :
    let H : ℝ := P.Psi (P.x2 k + u / 2) - P.Psi (P.x2 k) - P.Psi u
    (0 ≤ u → H ≤ (P.a - 1) * P.T - u / 2) ∧
    (-2 * P.L * P.R k ≤ u → u ≤ 0 → H = (P.a / 2 - 1) * u) ∧
    (u ≤ -2 * P.L * P.R k → H ≤ -(P.a - 1) * P.L * P.R k - u / 2) := by
  intro H
  have ho := P.stage_order k
  have hT := P.T_pos
  have ha := P.ha
  have hL := P.hL
  have hR := P.R_pos k
  refine ⟨fun hu0 => ?_, fun hulo hu0 => ?_, fun hulo => ?_⟩
  · -- Case 1: `0 ≤ u ≤ x0 (k + 1)`.
    have hmid_hi : P.x2 k + u / 2 ≤ P.x0 (k + 1) := by
      have hrel := ho.2.2.2.1
      have hx23 : P.x2 k < P.x3 k := ho.2.2.1
      have hx3p : 0 < P.x3 k := by dsimp [x3]; nlinarith
      nlinarith
    have hinc : P.Psi (P.x2 k + u / 2) - P.Psi (P.x2 k) ≤ u / 2 + (P.a - 1) * P.T := by
      by_cases h3 : P.x2 k + u / 2 ≤ P.x3 k
      · have h := (P.Psi_sb (by linarith : P.x2 k ≤ P.x2 k + u / 2)).2
        have hlen : u / 2 ≤ P.T := by dsimp [x2, x3] at h3; linarith
        nlinarith
      · have h3' : P.x3 k ≤ P.x2 k + u / 2 := le_of_not_ge h3
        have hA := (P.Psi_sb ho.2.2.1.le).2
        have hB : P.Psi (P.x2 k + u / 2) - P.Psi (P.x3 k) = P.x2 k + u / 2 - P.x3 k := by
          have hcon : ∫ t in P.x3 k..(P.x2 k + u / 2), P.Phi t =
              ∫ _t in P.x3 k..(P.x2 k + u / 2), (1 : ℝ) :=
            intervalIntegral.integral_congr fun t ht => by
              rw [Set.uIcc_of_le h3'] at ht; exact P.Phi_eq_one_between k ht.1 (ht.2.trans hmid_hi)
          rw [P.Psi_sub, hcon, intervalIntegral.integral_const, smul_eq_mul]; ring
        have hd : P.x3 k - P.x2 k = P.T := by dsimp [x2, x3]; ring
        rw [hd] at hA; linarith
    have hpu : u ≤ P.Psi u := P.Psi_ge_id u
    dsimp [H]; linarith
  · -- Case 2: `-2 L R_k ≤ u ≤ 0`, so `x2_k + u / 2 ∈ [x1_k, x2_k]` lies on the `a`-plateau.
    have hx1 : P.x1 k ≤ P.x2 k + u / 2 := by dsimp [x1, x2]; linarith
    have hx2 : P.x2 k + u / 2 ≤ P.x2 k := by linarith
    have hp := P.Psi_plateau_sub k hx1 hx2 le_rfl
    have hpu : P.Psi u = u := P.Psi_of_nonpos hu0
    dsimp [H]; linarith
  · -- Case 3: `u ≤ -2 L R_k < 0`, so the entire plateau `[x1_k, x2_k]` is crossed.
    have hu0 : u ≤ 0 := by nlinarith
    have hx1 : P.x2 k + u / 2 ≤ P.x1 k := by dsimp [x1, x2]; linarith
    have hp1 : P.Psi (P.x2 k) - P.Psi (P.x1 k) = P.a * (P.L * P.R k) := by
      rw [P.Psi_plateau_sub k le_rfl ho.2.1.le le_rfl]
      congr 1; dsimp [x1, x2]; ring
    have hp2 : P.x1 k - (P.x2 k + u / 2) ≤ P.Psi (P.x1 k) - P.Psi (P.x2 k + u / 2) :=
      (P.Psi_sb hx1).1
    have hd : P.x2 k - P.x1 k = P.L * P.R k := by dsimp [x1, x2]; ring
    have hpu : P.Psi u = u := P.Psi_of_nonpos hu0
    dsimp [H]; linarith
end MSParams
private lemma cPH_pk {m : ℕ} (hm : 0 < m)
    (P : MSParams) (W : WarpingData m) {a : ℝ} (ha_def : a = 2 * (m : ℝ) + 5)
    (hPa : P.a = a) (hPL : P.L = 1) (hwi0 : W.w ⟨0, hm⟩ = P.psi)
    (hwb : ∀ (i : Fin m) (u : ℝ), P.c0 ≤ deriv (W.w i) u)
    (hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ P.c0 * a)
    (hsw : ∀ v u : ℝ, ∑ i : Fin m, (W.w i v - W.w i u) =
      P.c0 * ((P.Psi v - P.Psi u) + ((m : ℝ) - 1) * (v - u)))
    (x : WarpedSpace W) (k : ℕ)
    (hRk_u : 10 * |x.coords.ofLp 0| + 10 * P.T + 10 ≤ P.R k) :
    let u₀ : ℝ := x.coords.ofLp 0
    let M_c : ℝ := (a + (m : ℝ)) * P.T + (a + 3 * (m : ℝ) + 2) * |u₀|
    let c_p : ℝ := exp (-(P.c0 * a) / 2) / ((2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c))
    c_p * (1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) ≤
      orbitalVolumeRatio (warpedVolume W) (warpedCyclicSubgroup W hm) x (2 * (P.x2 k - u₀)) := by
  have ha1 : 1 < a := by rw [ha_def]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hc0p : 0 < P.c0 := lt_of_lt_of_le zero_lt_one P.one_le_c0
  let u₀ : ℝ := x.coords.ofLp 0
  let Γ := warpedCyclicSubgroup W hm
  let μ := warpedVolume W
  let ρ2 : ℝ := 2 * (P.x2 k - u₀)
  let M_c : ℝ := (a + (m : ℝ)) * P.T + (a + 3 * (m : ℝ) + 2) * |u₀|
  let c_p : ℝ := exp (-(P.c0 * a) / 2) / ((2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c))
  have hu_abs : -|u₀| ≤ u₀ ∧ u₀ ≤ |u₀| := abs_le.mp le_rfl
  have hT := P.T_pos
  have ho := P.stage_order k
  have hx2_eq : P.x2 k = 2 * P.R k + P.T := by unfold MSParams.x2; rw [hPL]; ring
  have hρ2_6 : 6 ≤ ρ2 := by dsimp [ρ2]; linarith
  have hN := (wCyc_bds W hm hc0p hwb hwa x (by linarith : 2 ≤ ρ2)).1
  have hmid : x.coords.ofLp 0 + ρ2 / 2 = P.x2 k := by change u₀ + ρ2 / 2 = _; dsimp [ρ2]; ring
  have hN_lb : exp (-(P.c0 * a) / 2) * exp (P.c0 * P.Psi (P.x2 k)) ≤
      (orbitalCount Γ x ρ2 : ℝ) := by rw [hwi0, hmid] at hN; exact hN
  have hpt : ∀ u ∈ Icc (u₀ - ρ2) (u₀ + ρ2),
      (P.Psi ((ρ2 + u₀ + u) / 2) - P.Psi u) + ((m : ℝ) - 1) * ((ρ2 + u₀ + u) / 2 - u) ≤
      P.Psi (P.x2 k) + 2 * ((m : ℝ) - 1) * P.R k + M_c := fun u hu => by
    have harg : (ρ2 + u₀ + u) / 2 = P.x2 k + u / 2 - u₀ / 2 := by dsimp [ρ2]; ring
    have hsh : P.Psi ((ρ2 + u₀ + u) / 2) - P.Psi (P.x2 k + u / 2) ≤ a * |u₀| / 2 := by
      rw [harg]
      rcases le_total 0 u₀ with hu0 | hu0
      · have h := (P.Psi_sb (by linarith : P.x2 k + u / 2 - u₀ / 2 ≤ P.x2 k + u / 2)).1
        have hnn : 0 ≤ a * |u₀| / 2 := by positivity
        linarith
      · have h := (P.Psi_sb (by linarith : P.x2 k + u / 2 ≤ P.x2 k + u / 2 - u₀ / 2)).2
        rw [abs_of_nonpos hu0]; rw [hPa] at h; linarith
    have hu_top : u ≤ P.x0 (k + 1) := by
      have h1 : u ≤ 2 * P.x2 k + |u₀| := by dsimp [ρ2] at hu; linarith [hu.2, hu_abs.1]
      have hrel : 20 * a * P.x3 k = P.x0 (k + 1) := by rw [← hPa]; exact ho.2.2.2.1
      have hx23 : P.x2 k < P.x3 k := ho.2.2.1
      have hx3p : 0 < P.x3 k := by linarith
      have h20 : 20 * P.x3 k ≤ 20 * a * P.x3 k := by have := mul_le_r ha1.le hx3p.le; linarith
      linarith
    obtain ⟨hc1, hc2, hc3⟩ := P.Psi_pk k hu_top
    have hlin : ((m : ℝ) - 1) * ((ρ2 + u₀ + u) / 2 - u) ≤
        ((m : ℝ) - 1) * (2 * P.R k + P.T - u / 2 + |u₀| / 2) :=
      mul_le_l (by rw [harg, hx2_eq]; linarith [hu_abs.1]) hm1_nn
    rcases le_total 0 u with hu0 | hu0
    · have h1 := hc1 hu0; rw [hPa] at h1
      have hlu : ((m : ℝ) - 1) * (-u / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hm1_nn (by linarith)
      have hM : (a - 1) * P.T + ((m : ℝ) - 1) * P.T +
          (a / 2 + ((m : ℝ) - 1) / 2) * |u₀| ≤ M_c := by
        dsimp [M_c]
        have h1' := mul_le_r
          (by linarith : a / 2 + ((m : ℝ) - 1) / 2 ≤ a + 3 * (m : ℝ) + 2) (abs_nonneg u₀)
        linarith
      linarith
    · by_cases hpl : -2 * P.R k ≤ u
      · have h2 := hc2 (by rw [hPL]; linarith) hu0
        have hcoef : (P.a / 2 - 1 - ((m : ℝ) - 1) / 2) * u ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by rw [hPa, ha_def]; linarith) hu0
        have hM : ((m : ℝ) - 1) * P.T + (a / 2 + ((m : ℝ) - 1) / 2) * |u₀| ≤ M_c := by
          dsimp [M_c]
          have h1' := mul_le_r
            (by linarith : a / 2 + ((m : ℝ) - 1) / 2 ≤ a + 3 * (m : ℝ) + 2) (abs_nonneg u₀)
          have h2' := mul_le_r
            (by linarith : (m : ℝ) - 1 ≤ a + (m : ℝ)) hT.le
          linarith
        linarith
      · have h3 := hc3 (by rw [hPL]; linarith)
        rw [hPL, mul_one] at h3
        have hu_lo : -(4 * P.R k + 2 * P.T + 3 * |u₀|) ≤ u := by
          dsimp [ρ2] at hu; linarith [hu.1, hx2_eq, hu_abs.1]
        have hmu : -(m : ℝ) * (u / 2) ≤ (m : ℝ) * (2 * P.R k + P.T + (3 / 2 : ℝ) * |u₀|) := by
          have hm0 := mul_le_l
            (by linarith : -u / 2 ≤ 2 * P.R k + P.T + (3 / 2 : ℝ) * |u₀|)
            (Nat.cast_nonneg (α := ℝ) m)
          linarith
        have hR_coef : -(P.a - 1) * P.R k + 2 * ((m : ℝ) - 1) * P.R k +
            2 * (m : ℝ) * P.R k ≤ 2 * ((m : ℝ) - 1) * P.R k := by
          rw [hPa, ha_def]
          have he : -(2 * (m : ℝ) + 5 - 1) * P.R k + 2 * ((m : ℝ) - 1) * P.R k +
              2 * (m : ℝ) * P.R k = -4 * P.R k + 2 * ((m : ℝ) - 1) * P.R k := by ring
          rw [he]; linarith
        have hM : ((m : ℝ) - 1) * P.T + (m : ℝ) * P.T +
            (a / 2 + ((m : ℝ) - 1) / 2 + (3 / 2 : ℝ) * (m : ℝ)) * |u₀| ≤ M_c := by
          dsimp [M_c]
          have h1' := mul_le_r
            (by linarith : a / 2 + ((m : ℝ) - 1) / 2 + (3 / 2 : ℝ) * (m : ℝ) ≤
              a + 3 * (m : ℝ) + 2) (abs_nonneg u₀)
          have h2' := mul_le_r
            (by rw [ha_def]; linarith : ((m : ℝ) - 1) + (m : ℝ) ≤ a + (m : ℝ)) hT.le
          linarith
        linarith
  have hV := (wBall_bds W hm hc0p hwb hwa x (by linarith : 2 < ρ2)).2
  have hlen : 2 * ρ2 ≤ 10 * P.R k := by dsimp [ρ2]; linarith [hu_abs.1]
  have hct : Continuous (fun u : ℝ =>
      exp (∑ i : Fin m, (W.w i ((ρ2 + u₀ + u) / 2) - W.w i u))) :=
    wKer_cont W _ _
  have hint : ∫ u in Icc (u₀ - ρ2) (u₀ + ρ2),
      exp (∑ i : Fin m, (W.w i ((ρ2 + u₀ + u) / 2) - W.w i u)) ≤
      10 * P.R k * exp (P.c0 * (P.Psi (P.x2 k) + 2 * ((m : ℝ) - 1) * P.R k + M_c)) := by
    have hle := setIntegral_mono_on (μ := volume)
      (hct.continuousOn.integrableOn_compact isCompact_Icc)
      (integrableOn_const (C := exp (P.c0 * (P.Psi (P.x2 k) + 2 * ((m : ℝ) - 1) * P.R k + M_c)))
        (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun u hu => by
        rw [hsw]; exact exp_le_exp.mpr (mul_le_l (hpt u hu) hc0p.le)
    rw [setIntegral_const, smul_eq_mul,
      volume_real_Icc_of_le (by linarith : u₀ - ρ2 ≤ u₀ + ρ2)] at hle
    have hsub : (u₀ + ρ2) - (u₀ - ρ2) = 2 * ρ2 := by ring
    rw [hsub] at hle; exact hle.trans (mul_le_r hlen (exp_pos _).le)
  have hV_ub : ballVolume μ x ρ2 ≤ ((2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c)) * P.R k *
        exp (P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) *
        exp (P.c0 * P.Psi (P.x2 k)) := by
    refine hV.trans ((mul_le_l hint
      (by have := lC_pos hc0p; positivity)).trans_eq ?_)
    have hex : P.c0 * (P.Psi (P.x2 k) + 2 * ((m : ℝ) - 1) * P.R k + M_c) =
        P.c0 * P.Psi (P.x2 k) + P.c0 * (2 * ((m : ℝ) - 1)) * P.R k + P.c0 * M_c := by ring
    rw [hex, exp_add, exp_add]; ring
  have hVpos := (wVol_bpos W x (by linarith : 0 < ρ2)).1
  have hRp : 0 < P.R k := by linarith
  unfold orbitalVolumeRatio; rw [le_div_iff₀ hVpos]
  calc c_p * (1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) * ballVolume μ x ρ2
      ≤ c_p * (1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) *
          (((2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c)) * P.R k *
            exp (P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) *
            exp (P.c0 * P.Psi (P.x2 k))) :=
        mul_le_l hV_ub (by have := lC_pos hc0p; positivity)
    _ = exp (-(P.c0 * a) / 2) * exp (P.c0 * P.Psi (P.x2 k)) := by
        have hcan : exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) *
            exp (P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) = 1 := by
          rw [← exp_add]
          have hz : -P.c0 * (2 * ((m : ℝ) - 1)) * P.R k +
              P.c0 * (2 * ((m : ℝ) - 1)) * P.R k = 0 := by ring
          rw [hz, exp_zero]
        dsimp only [c_p]
        have hD : (2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c) ≠ 0 := by
          have := lC_pos hc0p; positivity
        calc exp (-(P.c0 * a) / 2) /
                ((2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c)) *
                (1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) *
                (((2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c)) * P.R k *
                  exp (P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) *
                  exp (P.c0 * P.Psi (P.x2 k)))
            = exp (-(P.c0 * a) / 2) * (exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) *
                  exp (P.c0 * (2 * ((m : ℝ) - 1)) * P.R k)) *
                exp (P.c0 * P.Psi (P.x2 k)) := by
              have hL0 : (2 * layerConst P.c0) ^ m ≠ 0 := by have := lC_pos hc0p; positivity
              field_simp [hD, hRp.ne', hL0]
          _ = exp (-(P.c0 * a) / 2) * exp (P.c0 * P.Psi (P.x2 k)) := by
              rw [hcan, mul_one]
    _ ≤ (orbitalCount Γ x ρ2 : ℝ) := hN_lb
private lemma cPH_pt {m : ℕ} (hm : 0 < m)
    (P : MSParams) (W : WarpingData m) {a : ℝ} (ha_def : a = 2 * (m : ℝ) + 5)
    (hPa : P.a = a) (hPL : P.L = 1) (hwi0 : W.w ⟨0, hm⟩ = P.psi)
    (hwb : ∀ (i : Fin m) (u : ℝ), P.c0 ≤ deriv (W.w i) u)
    (hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ P.c0 * a)
    (hsw : ∀ v u : ℝ, ∑ i : Fin m, (W.w i v - W.w i u) =
      P.c0 * ((P.Psi v - P.Psi u) + ((m : ℝ) - 1) * (v - u)))
    (x : WarpedSpace W) :
    ¬ IsOrbitalVolumeQuasiDecreasing (warpedVolume W) (warpedCyclicSubgroup W hm) x ∧
      ¬ IsAsymptoticallyDecreasing
          (orbitalVolumeRatio (warpedVolume W) (warpedCyclicSubgroup W hm) x) := by
  have ha1 : 1 < a := by rw [ha_def]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have _ := ha1
  have hc0p : 0 < P.c0 := lt_of_lt_of_le zero_lt_one P.one_le_c0
  let Γ := warpedCyclicSubgroup W hm
  let μ := warpedVolume W
  let u₀ : ℝ := x.coords.ofLp 0
  let ρ1 : ℕ → ℝ := fun k => 2 * (P.x0 k - u₀)
  let ρ2 : ℕ → ℝ := fun k => 2 * (P.x2 k - u₀)
  have hnqd : ¬ IsOrbitalVolumeQuasiDecreasing μ Γ x := by
    refine not_qd_jmp ?_
    intro ρ₀ C _ hC
    have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    let C_v : ℝ := (2 * layerConst P.c0 + 1) / ((2 * exp (-(P.c0 * a)) / sqrt (m : ℝ)) ^ m *
        exp (-(P.c0 * (m : ℝ) * (2 * (|u₀| + 1)))))
    have hC_v : 0 < C_v := by have := lC_pos hc0p; positivity
    let M_c : ℝ := (a + (m : ℝ)) * P.T + (a + 3 * (m : ℝ) + 2) * |u₀|
    let c_p : ℝ := exp (-(P.c0 * a) / 2) / ((2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c))
    have hc_p : 0 < c_p := by have := lC_pos hc0p; positivity
    have hrtop : Tendsto
        (fun k => (c_p / C_v) * (exp ((1 / 5 : ℝ) * P.c0 * P.R k))) atTop atTop :=
      (tendsto_exp_atTop.comp
        (P.R_tendsto.const_mul_atTop (by positivity))).const_mul_atTop (by positivity)
    have hthresh : max 100 (max (10 * |u₀| + 10 * P.T + 10) (|ρ₀| + |u₀| + 10)) ≤
        max 100 (max (10 * |u₀| + 10 * P.T + 10) (|ρ₀| + |u₀| + 10)) := le_rfl
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (P.R_tendsto.eventually_ge_atTop
      (max (100 / ((1 / 10 : ℝ) * P.c0) ^ 2 + 100)
        (max (10 * |u₀| + 10 * P.T + 10) (|ρ₀| + |u₀| + 10))))
    obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp (hrtop.eventually_gt_atTop C)
    let k : ℕ := max k₁ k₂
    have hRka := hk₁ k (le_max_left _ _)
    have hRke : 100 / ((1 / 10 : ℝ) * P.c0) ^ 2 + 100 ≤ P.R k := (le_max_left _ _).trans hRka
    have hRk_u : 10 * |u₀| + 10 * P.T + 10 ≤ P.R k :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hRka
    have hRk_ρ : |ρ₀| + |u₀| + 10 ≤ P.R k :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hRka
    have hu_abs : -|u₀| ≤ u₀ ∧ u₀ ≤ |u₀| := abs_le.mp le_rfl
    have hρ₀_abs : -|ρ₀| ≤ ρ₀ ∧ ρ₀ ≤ |ρ₀| := abs_le.mp le_rfl
    have hT := P.T_pos
    have ho := P.stage_order k
    have hρ1_ge : ρ₀ ≤ ρ1 k := by dsimp [ρ1, MSParams.x0]; linarith
    have hρ1_6 : 6 ≤ ρ1 k := by dsimp [ρ1, MSParams.x0]; linarith
    have hρ12 : ρ1 k ≤ ρ2 k := by dsimp [ρ1, ρ2]; linarith [ho.1, ho.2.1]
    have hρ2_6 : 6 ≤ ρ2 k := hρ1_6.trans hρ12
    have hvub : orbitalVolumeRatio μ Γ x (ρ1 k) ≤
        C_v * exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k) := by
      have hN := (wCyc_bds W hm hc0p hwb hwa x
        (by linarith : 2 ≤ ρ1 k)).2
      have hmid : x.coords.ofLp 0 + ρ1 k / 2 = P.x0 k := by change u₀ + _ = _; dsimp [ρ1]; ring
      have hN_ub : (orbitalCount Γ x (ρ1 k) : ℝ) ≤
          (2 * layerConst P.c0 + 1) * exp (P.c0 * ((17 / 16 : ℝ) * P.R k)) := by
        have h1 : 1 ≤ exp (P.psi (P.x0 k)) := one_le_exp (mul_nonneg hc0p.le
            ((by change (0 : ℝ) ≤ P.R k; linarith : 0 ≤ P.x0 k).trans (P.Psi_ge_id _)))
        have hle1 : (orbitalCount Γ x (ρ1 k) : ℝ) ≤
            (2 * layerConst P.c0 + 1) * exp (P.psi (P.x0 k)) := by
          rw [hwi0, hmid] at hN; change (orbitalCount Γ x (ρ1 k) : ℝ) ≤ _ at hN; linarith
        refine hle1.trans (mul_le_l (exp_le_exp.mpr ?_)
          (by have := lC_pos hc0p; positivity))
        unfold MSParams.psi; exact mul_le_l (P.Psi_x0_le k) hc0p.le
      have hV := (wBall_bds W hm hc0p hwb hwa x (by linarith : 2 < ρ1 k)).1
      have hsub : Icc (u₀ - ρ1 k + 2) (u₀ - ρ1 k + 3) ⊆ Icc (u₀ - ρ1 k + 2) (u₀ + ρ1 k - 2) :=
        Icc_subset_Icc le_rfl (by linarith)
      let E_v : ℝ := (2 * (m : ℝ)) * P.R k
      have hpt : ∀ u ∈ Icc (u₀ - ρ1 k + 2) (u₀ - ρ1 k + 3),
          exp (-(P.c0 * (m : ℝ) * (2 * (|u₀| + 1)))) * exp (P.c0 * E_v) ≤
          exp (∑ i : Fin m, (W.w i ((ρ1 k + u₀ + u) / 2) - W.w i u)) := fun u hu => by
        rw [hsw, ← exp_add]
        refine exp_le_exp.mpr ?_
        have hpu : P.Psi u = u :=
          P.Psi_of_nonpos (by dsimp [ρ1, MSParams.x0] at hu; linarith [hu.2, hu_abs.2])
        have hpm := P.Psi_ge_id ((ρ1 k + u₀ + u) / 2)
        have h2 : 2 * P.R k - 2 * (|u₀| + 1) ≤ (ρ1 k + u₀ + u) / 2 - u := by
          have he : (ρ1 k + u₀ + u) / 2 - u = (ρ1 k + u₀ - u) / 2 := by ring
          rw [he]; dsimp [ρ1, MSParams.x0] at hu ⊢; linarith [hu.2, hu_abs.2]
        have h1 : 2 * P.R k - 2 * (|u₀| + 1) ≤ P.Psi ((ρ1 k + u₀ + u) / 2) - P.Psi u := by linarith
        have h3 : ((m : ℝ) - 1) * (2 * P.R k - 2 * (|u₀| + 1)) ≤
            ((m : ℝ) - 1) * ((ρ1 k + u₀ + u) / 2 - u) :=
          mul_le_l h2 hm1_nn
        have h4 : E_v - (m : ℝ) * (2 * (|u₀| + 1)) ≤ (P.Psi ((ρ1 k + u₀ + u) / 2) - P.Psi u) +
            ((m : ℝ) - 1) * ((ρ1 k + u₀ + u) / 2 - u) := by dsimp [E_v]; linarith
        nlinarith
      have hct : Continuous (fun u : ℝ =>
          exp (∑ i : Fin m, (W.w i ((ρ1 k + u₀ + u) / 2) - W.w i u))) :=
        wKer_cont W _ _
      have hint : exp (-(P.c0 * (m : ℝ) * (2 * (|u₀| + 1)))) * exp (P.c0 * E_v) ≤
          ∫ u in Icc (u₀ - ρ1 k + 2) (u₀ + ρ1 k - 2),
            exp (∑ i : Fin m, (W.w i ((ρ1 k + u₀ + u) / 2) - W.w i u)) := by
        have hc : ∫ _u in Icc (u₀ - ρ1 k + 2) (u₀ - ρ1 k + 3),
            exp (-(P.c0 * (m : ℝ) * (2 * (|u₀| + 1)))) * exp (P.c0 * E_v) =
            exp (-(P.c0 * (m : ℝ) * (2 * (|u₀| + 1)))) * exp (P.c0 * E_v) := by
          rw [setIntegral_const, smul_eq_mul,
            volume_real_Icc_of_le (by linarith : u₀ - ρ1 k + 2 ≤ u₀ - ρ1 k + 3)]
          ring
        rw [← hc]
        exact (setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (hct.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc hpt).trans
          (setIntegral_mono_set (hct.continuousOn.integrableOn_compact isCompact_Icc)
            (Eventually.of_forall fun _ => (exp_pos _).le) hsub.eventuallyLE)
      have hV_lb : ((2 * exp (-(P.c0 * a)) / sqrt (m : ℝ)) ^ m *
          exp (-(P.c0 * (m : ℝ) * (2 * (|u₀| + 1))))) * exp (P.c0 * E_v) ≤
          ballVolume μ x (ρ1 k) := by
        rw [mul_assoc]; exact (mul_le_l hint (by positivity)).trans hV
      have hVpos := (wVol_bpos W x (by linarith : 0 < ρ1 k)).1
      have hgap : exp (P.c0 * ((17 / 16 : ℝ) * P.R k)) ≤
          exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k) * exp (P.c0 * E_v) := by
        rw [← exp_add]
        refine exp_le_exp.mpr ?_
        have hcr : 0 ≤ P.c0 * P.R k := mul_nonneg hc0p.le (by linarith)
        have hcoef : (17 / 16 : ℝ) ≤ -((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) + 2 * (m : ℝ) := by
          linarith
        have hm1 := mul_le_l hcoef hcr
        dsimp [E_v]; linarith
      unfold orbitalVolumeRatio; rw [div_le_iff₀ hVpos]
      calc (orbitalCount Γ x (ρ1 k) : ℝ)
          ≤ (2 * layerConst P.c0 + 1) * (exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k) *
                exp (P.c0 * E_v)) :=
            hN_ub.trans (mul_le_l hgap
              (by have := lC_pos hc0p; positivity))
        _ = C_v * exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k) *
              (((2 * exp (-(P.c0 * a)) / sqrt (m : ℝ)) ^ m *
                exp (-(P.c0 * (m : ℝ) * (2 * (|u₀| + 1))))) * exp (P.c0 * E_v)) := by
            dsimp only [C_v]; field_simp
        _ ≤ _ := mul_le_l hV_lb (by positivity)
    have _ := hρ2_6
    have hpkl : c_p * (1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) ≤
        orbitalVolumeRatio μ Γ x (ρ2 k) :=
      cPH_pk hm P W ha_def hPa hPL hwi0 hwb hwa hsw x k hRk_u
    have hRp : 0 < P.R k := by linarith
    have hRle : P.R k ≤ exp ((1 / 10 : ℝ) * P.c0 * P.R k) := by
      let t : ℝ := (1 / 10 : ℝ) * P.c0 * P.R k
      have ht_nn : 0 ≤ t := by positivity
      have hquad : t ^ 2 / 2 ≤ exp t := by
        have h := sum_le_exp_of_nonneg ht_nn 3
        simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.succ_eq_add_one,
          Nat.mul_one, pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h
        linarith
      have hlarge : P.R k ≤ t ^ 2 / 2 := by
        have hs : 0 < ((1 / 10 : ℝ) * P.c0) ^ 2 := by positivity
        have h1 : 2 ≤ ((1 / 10 : ℝ) * P.c0) ^ 2 * P.R k := by
          calc (2 : ℝ) ≤ 100 := by norm_num
            _ = ((1 / 10 : ℝ) * P.c0) ^ 2 * (100 / ((1 / 10 : ℝ) * P.c0) ^ 2) := by
                field_simp [hs.ne']
            _ ≤ ((1 / 10 : ℝ) * P.c0) ^ 2 * P.R k :=
                mul_le_l (by linarith [hRke]) hs.le
        dsimp [t]
        have he : ((1 / 10 : ℝ) * P.c0 * P.R k) ^ 2 / 2 =
            (((1 / 10 : ℝ) * P.c0) ^ 2 * P.R k / 2) * P.R k := by ring
        rw [he]; exact le_mul_of_one_le_left hRp.le (by linarith)
      exact hlarge.trans hquad
    have h1 : exp (-((1 / 10 : ℝ) * P.c0 * P.R k)) ≤ 1 / P.R k := by
      rw [exp_neg]; exact (inv_anti₀ hRp hRle).trans_eq (one_div _).symm
    have hgt : C < (c_p / C_v) * exp ((1 / 5 : ℝ) * P.c0 * P.R k) := hk₂ k (le_max_right _ _)
    refine ⟨ρ1 k, ρ2 k, by linarith, hρ1_ge, hρ12, ?_⟩
    calc C * orbitalVolumeRatio μ Γ x (ρ1 k)
        ≤ C * (C_v * exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k)) :=
          mul_le_l hvub hC.le
      _ < ((c_p / C_v) * exp ((1 / 5 : ℝ) * P.c0 * P.R k)) *
            (C_v * exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k)) :=
          mul_lt_mul_of_pos_right hgt (by positivity)
      _ = c_p * (exp (-((1 / 10 : ℝ) * P.c0 * P.R k)) *
            exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k)) := by
          have he : (1 / 5 : ℝ) * P.c0 * P.R k +
              (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k) =
              -((1 / 10 : ℝ) * P.c0 * P.R k) + -P.c0 * (2 * ((m : ℝ) - 1)) * P.R k := by ring
          have hex : exp ((1 / 5 : ℝ) * P.c0 * P.R k) *
              exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k) =
              exp (-((1 / 10 : ℝ) * P.c0 * P.R k)) *
                exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) := by
            rw [← exp_add, ← exp_add, he]
          calc ((c_p / C_v) * exp ((1 / 5 : ℝ) * P.c0 * P.R k)) *
                  (C_v * exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k))
              = (c_p / C_v * C_v) * (exp ((1 / 5 : ℝ) * P.c0 * P.R k) *
                  exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k)) := by ring
            _ = _ := by rw [div_mul_cancel₀ _ hC_v.ne', hex]
      _ ≤ c_p * (1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) := by
          have h1' : exp (-((1 / 10 : ℝ) * P.c0 * P.R k)) *
              exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) ≤
              (1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) :=
            mul_le_r h1 (exp_pos _).le
          calc c_p * (exp (-((1 / 10 : ℝ) * P.c0 * P.R k)) *
                  exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k))
              ≤ c_p * ((1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k)) :=
                mul_le_l h1' hc_p.le
            _ = _ := by ring
      _ ≤ orbitalVolumeRatio μ Γ x (ρ2 k) := hpkl
  exact ⟨hnqd,
    fun had => hnqd (isOrbitalVolumeQuasiDecreasing_of_isAsymptoticallyDecreasing had)⟩

/-- Infinite cyclic finitely generated counterexample in every dimension `n ≥ 2`. -/
theorem cyclic_pinchedHadamard_counterexample (n : ℕ) (hn : 2 ≤ n) :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsRiemannianManifold (𝓡 n) M)
      (_ : MeasurableSpace M) (_ : BorelSpace M)
      (μ : Measure M) (Γ : Subgroup (M ≃ᵢ M)) (κ : ℝ),
      1 < κ ∧
      IsCartanHadamardManifold n M ∧
      HasPinchedSectionalCurvature n M (-κ) (-1) ∧
      IsRiemannianVolume n M μ ∧
      IsDiscreteIsometrySubgroup Γ ∧
      Group.FG Γ ∧
      Nonempty (Γ ≃* Multiplicative ℤ) ∧
      ∀ x : M, ¬ IsOrbitalVolumeQuasiDecreasing μ Γ x ∧
        ¬ IsAsymptoticallyDecreasing (orbitalVolumeRatio μ Γ x) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 0 < m := by omega
  let i₀ : Fin m := ⟨0, hm⟩
  let a : ℝ := 2 * (m : ℝ) + 5
  have ha1 : 1 < a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) m]
  let P : MSParams := ⟨a, 1, 1 / 2, ha1, zero_lt_one, by norm_num, le_rfl⟩
  let κ : ℝ := 2 * a ^ 2 + 1
  have hκ1 : 1 < κ := by dsimp [κ]; nlinarith
  have hpinch : (P.a ^ 2 + P.η) / (1 - P.η) = κ := by
    change (a ^ 2 + 1 / 2) / (1 - 1 / 2) = 2 * a ^ 2 + 1; ring
  have hc0p : 0 < P.c0 := lt_of_lt_of_le zero_lt_one P.one_le_c0
  have hc0_sq : P.c0 ^ 2 = 2 := by rw [P.c0_sq]; change 1 / (1 - (1 / 2 : ℝ)) = 2; norm_num
  let W : WarpingData m :=
    { w := fun i => if i = i₀ then P.psi else fun u => P.c0 * u
      smooth := fun i => by
        by_cases hi : i = i₀
        · rw [if_pos hi]; exact P.psi_contDiff
        · rw [if_neg hi]; exact contDiff_const.mul contDiff_id }
  have hdlin : deriv (fun u : ℝ => P.c0 * u) = fun _ => P.c0 :=
    funext fun u => (((hasDerivAt_id u).const_mul P.c0).deriv).trans (mul_one P.c0)
  have hwb : ∀ (i : Fin m) (u : ℝ), P.c0 ≤ deriv (W.w i) u := fun i u => by
    dsimp [W]
    split_ifs
    · exact (P.psi_db u).1
    · rw [hdlin]
  have hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ P.c0 * a := fun i u => by
    dsimp [W]
    split_ifs
    · exact (P.psi_db u).2
    · rw [hdlin]; nlinarith [ha1]
  have hcurv : HasPinchedSectionalCurvature (m + 1) (WarpedSpace W) (-κ) (-1) := by
    refine warped_hasPinchedSectionalCurvature W (fun i u => ⟨?_, ?_⟩) (fun i j _ u => ⟨?_, ?_⟩)
    · dsimp [W]; split_ifs
      · have h := (P.psi_rc u).1
        rw [neg_div, hpinch] at h; exact h
      · rw [hdlin, deriv_const, zero_sub, hc0_sq]; dsimp [κ]; nlinarith
    · dsimp [W]; split_ifs
      · exact (P.psi_rc u).2
      · rw [hdlin, deriv_const, zero_sub, hc0_sq]; norm_num
    · have hi := hwa i u; have hj := hwa j u
      have hi0 := hwb i u; have hj0 := hwb j u
      have hprod : deriv (W.w i) u * deriv (W.w j) u ≤ P.c0 ^ 2 * a ^ 2 := by nlinarith
      rw [hc0_sq] at hprod; dsimp [κ]; linarith
    · have hi := hwb i u; have hj := hwb j u
      have hprod : P.c0 ^ 2 ≤ deriv (W.w i) u * deriv (W.w j) u := by nlinarith
      rw [hc0_sq] at hprod; linarith
  have hsw : ∀ v u : ℝ, ∑ i : Fin m, (W.w i v - W.w i u) =
        P.c0 * ((P.Psi v - P.Psi u) + ((m : ℝ) - 1) * (v - u)) := fun v u => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : W.w i₀ v - W.w i₀ u = P.c0 * (P.Psi v - P.Psi u) := by simp [W, MSParams.psi]; ring
    have hrest : ∑ j ∈ Finset.univ.erase i₀, (W.w j v - W.w j u) =
        ((m : ℝ) - 1) * (P.c0 * (v - u)) := by
      have hcongr : ∑ j ∈ Finset.univ.erase i₀, (W.w j v - W.w j u) =
          ∑ _j ∈ Finset.univ.erase i₀, (P.c0 * (v - u)) :=
        sum_congr rfl fun j hj => by
          have hne : j ≠ i₀ := (mem_erase.mp hj).1
          simp [W, hne]; ring
      have hcard : ((Finset.univ.erase i₀ : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), card_univ, card_fin,
          Nat.cast_sub hm, Nat.cast_one]
      rw [hcongr, sum_const, nsmul_eq_mul, hcard]
    rw [h0, hrest]; ring
  let Γ := warpedCyclicSubgroup W hm
  let μ := warpedVolume W
  refine ⟨WarpedSpace W, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    μ, Γ, κ, hκ1,
    warped_isCartanHadamardManifold W (fun i u => hc0p.le.trans (hwb i u))
      (fun i u => by
        dsimp [W]; split_ifs
        · linarith [(P.psi_rc u).2]
        · rw [hdlin, deriv_const]; exact sq_nonneg _),
    hcurv, warpedVolume_isRiemannianVolume W,
    wCyc_disc W hm hc0p hwb,
    wCyc_fg W hm,
    warpedCyclicSubgroup_equiv W hm, ?_⟩
  exact cPH_pt hm P W rfl rfl rfl (by simp [W, i₀]) hwb hwa hsw

/-- Negative resolution of MathOverflow #291593 (`user50806`) on Cartan-Hadamard manifolds. -/
theorem mathoverflow_291593 : ¬ (∀ (n : ℕ), 1 ≤ n →
      ∀ (M : Type) [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
        [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (TangentSpace (𝓡 n) : M → Type _)]
        [IsRiemannianManifold (𝓡 n) M]
        [MeasurableSpace M] [BorelSpace M],
        IsCartanHadamardManifold n M →
        ∀ (μ : Measure M), IsRiemannianVolume n M μ →
        ∀ (Γ : Subgroup (M ≃ᵢ M)), IsDiscreteIsometrySubgroup Γ → Group.FG Γ →
        ∀ x : M, IsOrbitalVolumeQuasiDecreasing μ Γ x) := by
  intro hall
  obtain ⟨M, h1, h2, h3, h4, h5, h6, h7, h8, μ, Γ, _, _, hCH, _, hvol, hdisc, hfg, _, hx⟩ :=
    cyclic_pinchedHadamard_counterexample 2 (by norm_num)
  have hne : Nonempty M := hCH.2.1.toNonempty
  obtain ⟨x₀⟩ := hne
  exact (hx x₀).1 (@hall 2 (by norm_num) M h1 h2 h3 h4 h5 h6 h7 h8 hCH μ hvol Γ hdisc hfg x₀)

/-! ### Section 5: Constant sectional curvature `K ≡ -1` (real hyperbolic space `H^n`, `n ≥ 2`) -/

/-- Linear warping data `w_i(u) = u` for real hyperbolic `(m + 1)`-space `H^{m + 1}`. -/
def hypW (m : ℕ) : WarpingData m where
  w _ := id
  smooth _ := contDiff_id

/-- Real hyperbolic `(m + 1)`-space `H^{m + 1} = WarpedSpace (hypW m)`. -/
abbrev HyperbolicSpace (m : ℕ) : Type := WarpedSpace (hypW m)

/-! #### Upper-half-space distance formula, transitive isometries, and sharp ball-volume scaling -/

/-- Upper-half-space vertical coordinate `y(p) = exp(p_0) > 0` on `HyperbolicSpace m`. -/
noncomputable def hypY {m : ℕ} (p : HyperbolicSpace m) : ℝ := exp (p.coords.ofLp 0)

/-- Upper-half-space horizontal coordinate `v(p) ∈ ℝ^m` on `HyperbolicSpace m`. -/
noncomputable def hypV {m : ℕ} (p : HyperbolicSpace m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => p.coords.ofLp i.succ)
/-- Construct a point of `HyperbolicSpace m` from `(y, v) ∈ (0, ∞) × ℝ^m`. -/
noncomputable def hypOfUHS {m : ℕ} (y : ℝ) (v : EuclideanSpace ℝ (Fin m)) : HyperbolicSpace m :=
  wMk (hypW m) (log y) v.ofLp
@[simp] lemma hypY_ofUHS {m : ℕ} {y : ℝ} (hy : 0 < y) (v : EuclideanSpace ℝ (Fin m)) :
    hypY (hypOfUHS y v) = y := exp_log hy
@[simp] lemma hypV_ofUHS {m : ℕ} (y : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    hypV (hypOfUHS y v) = v := rfl
/-! #### Multi-scale ultra-parallel free Schottky counterexamples in `H^n` (`n ≥ 2`) -/
end Mathoverflow291593

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291593.main) :=
  fun h => Mathoverflow291593.mathoverflow_291593 fun n hn M _ _ _ _ _ _ _ _ hCH μ hμ Γ hΓ hfg x =>
    h n hn M ⟨hCH.2.1, hCH.2.2.1, hCH.1, hCH.2.2.2⟩ μ hμ Γ hΓ hfg x
