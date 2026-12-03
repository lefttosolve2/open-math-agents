import OMAStatements.S_arxiv_2611_27153
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# Isomorphic Nonembeddings of Endpoint Lorentz Spaces under Projective Tensor Products

We resolve the nonreflexive `q = 1` threshold problem of Ying Xu, Zhiyao Fang, and Qi Liu
(`arXiv:2611.27153`, Theorem 3.8 and Remark 3.10) on the persistence of the atomic-to-nonatomic
Lorentz space nonembedding `ℓ_{p,1} ↪̸ L_{p,1}(0, 1)` under completed projective tensor products,
and establish the complete endpoint `q = 1` scalar `L₁(Ω, μ)` phase transition across `1 < p < ∞`
over both `ℝ` and `ℂ` (`[RCLike 𝕜]`).

## Main Results

1. `arxiv_2611_27153`: For every scalar field `𝕜` with
   `[RCLike 𝕜]`, every `1 < p < ∞`, every `ℓ₁`-FDD Banach space `X ≅ (⨁_{n : ℕ} F_n)_{ℓ₁}`
   (`0 < dim_𝕜 F_n < ∞`, with no bound on `dim_𝕜 F_n` or Banach-Mazur geometry), and every
   nontrivial Banach space `Y`, `ℓ_{p,1}(𝕜) ⊗̂_π Y` does not isomorphically embed into
   `L_{p,1}((0, 1); 𝕜) ⊗̂_π X`. In particular, `ℓ_{p,1} ⊗̂_π X ↪̸ L_{p,1}(0, 1) ⊗̂_π X`.
2. `stabilizationClass_nonembedding`, `base_lorentz_nonembedding`,
   `finiteBlock_l1Sum_nonembedding`, and `l1_isomorphicallyEmbeds_lorentzSeq`: Extension to the
   entire stabilization class `𝒞` of nontrivial Banach spaces isomorphic to complemented subspaces
   of `ℓ₁`-sums of finite-dimensional spaces (completing Theorem 5.7 of `arXiv:2611.27153` at
   `q = 1`), yielding self-contained proofs of `ℓ_{p,1} ↪̸ L_{p,1}(0, 1)` (including `p = 2`) and
   `ℓ_{p,1} ↪̸ (⨁_{n : ℕ} ℓ_{p,1}^{n+1})_{ℓ₁}` despite `ℓ₁ ↪ ℓ_{p,1}`.
3. `lorentzSeq_isomorphicallyEmbeds_L1` and `scalar_L1_dichotomy_subquadratic`: For every
   `1 < p < 2` and every standard Borel probability space `(Ω, μ)` with `X = L₁(Ω, μ; 𝕜)`,
   `ℓ_{p,1} ⊗̂_π X ↪ L_{p,1}(0, 1) ⊗̂_π X` holds if and only if the nonatomic part of `μ` has
   positive measure, if and only if `X ≅ L₁((0, 1); 𝕜)`, extending Theorem 3.12 of
   `arXiv:2611.27153` to `q = 1` via an explicit dyadic Bernoulli-Rademacher thinning embedding.
4. `scalar_L1_nonembedding_superquadratic`: Sharp super-quadratic reversal for `2 < p < ∞`: for
   every measurable space `(Ω, μ)` (including nonatomic `L₁(0, 1)`) and every nontrivial Banach
   space `Y`, `ℓ_{p,1}(𝕜) ⊗̂_π Y ↪̸ L_{p,1}((0, 1); 𝕜) ⊗̂_π L₁(Ω, μ; 𝕜)`.
5. `endpoint_p1_projectiveTensor_embeds`, `exists_isLorentzSpace_one`, and
   `exists_isProjectiveTensor`: Sharpness at `p = 1` (`ℓ_{1,1} ⊗̂_π X ↪ L_{1,1}(0, 1) ⊗̂_π X` for
   every Banach space `X`) together with complete Banach-space realizations and non-vacuity of all
   Lorentz and completed projective tensor product predicates.
-/

namespace Arxiv261127153

open Filter MeasureTheory Set Topology

/-! ## Section 1. Core Definitions and Endpoint Lorentz Banach Spaces -/

/-- Lebesgue measure restricted to the open unit interval `(0, 1) ⊆ ℝ`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

/-- Decreasing rearrangement `f*(t) = inf {s ≥ 0 : μ {x | s < ‖f x‖} ≤ t}` in `ENNReal`. -/
noncomputable def decreasingRearrangement {α 𝕜 : Type*} [MeasurableSpace α] [NormedAddCommGroup 𝕜]
    (μ : Measure α) (f : α → 𝕜) (t : ℝ) : ENNReal :=
  sInf {s : ENNReal | μ {x : α | s < (‖f x‖₊ : ENNReal)} ≤ ENNReal.ofReal t}

/-- The Lorentz `(p, q)` quasi-norm `‖f‖_{p,q} = (∫_{t > 0} (t^{1/p} f*(t))^q dt / t)^{1/q}` in
`ENNReal`. For `μ = volume.restrict (Ioo 0 1)`, `f*(t) = 0` for `t ≥ 1`, recovering the integral
over `(0, 1)`. -/
noncomputable def eLorentzNorm {α 𝕜 : Type*} [MeasurableSpace α] [NormedAddCommGroup 𝕜]
    (μ : Measure α) (p q : ℝ) (f : α → 𝕜) : ENNReal :=
  (∫⁻ t in Ioi (0 : ℝ),
    (ENNReal.ofReal (t ^ (1 / p)) * decreasingRearrangement μ f t) ^ q /
      ENNReal.ofReal t) ^ (1 / q)

/-- A `𝕜`-normed space `E` is a model of the Lorentz space `L_{p,q}(μ; 𝕜)` if it identifies
linearly with the space of `μ`-a.e. equivalence classes of finite `eLorentzNorm μ p q`, with norm
equivalent to `eLorentzNorm μ p q`. -/
def IsLorentzSpace {α : Type*} [MeasurableSpace α] (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure α) (p q : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∃ (T : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) (c C : ℝ),
    0 < c ∧ 0 < C ∧ Function.Injective T ∧
    (∀ g : α →ₘ[μ] 𝕜, (∃ x : E, T x = g) ↔ eLorentzNorm μ p q g < ⊤) ∧
    ∀ x : E,
      ENNReal.ofReal (c * ‖x‖) ≤ eLorentzNorm μ p q (T x) ∧
      eLorentzNorm μ p q (T x) ≤ ENNReal.ofReal (C * ‖x‖)

/-- Existence of a bounded `𝕜`-linear isomorphic embedding `T : E →L[𝕜] F` (`c ‖x‖ ≤ ‖T x‖`). -/
def IsomorphicallyEmbeds (𝕜 : Type*) [RCLike 𝕜] (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] : Prop :=
  ∃ (T : E →L[𝕜] F) (c : ℝ), 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖T x‖

/-- `E` embeds as a complemented `𝕜`-Banach subspace of `F` (`R ∘ J = id_E`). -/
def IsComplementedSubspace (𝕜 : Type*) [RCLike 𝕜] (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] : Prop :=
  ∃ (J : E →L[𝕜] F) (R : F →L[𝕜] E), ∀ x : E, R (J x) = x

/-- A `𝕜`-Banach space `X` is an `ℓ₁`-FDD factor if `X ≅ (⨁_{n : ℕ} F_n)_{ℓ₁}` for a sequence of
finite-dimensional nontrivial `𝕜`-normed spaces `F_n` (with no uniform bound on `dim_𝕜 F_n` or
their Banach-Mazur geometry). -/
def IsL1FDD.{u} (𝕜 : Type*) [RCLike 𝕜] (X : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ (F : ℕ → Type u) (_ : ∀ n, NormedAddCommGroup (F n))
    (_ : ∀ n, NormedSpace 𝕜 (F n)),
    (∀ n, FiniteDimensional 𝕜 (F n)) ∧
    (∀ n, Nontrivial (F n)) ∧
    Nonempty (X ≃L[𝕜] lp F 1)

/-- A `𝕜`-Banach space `X` belongs to the stabilization class `𝒞` if `X` embeds as a complemented
subspace of an `ℓ₁`-direct sum `(⨁_{n : ℕ} F_n)_{ℓ₁}` of finite-dimensional `𝕜`-normed spaces. -/
def IsInStabilizationClass.{u} (𝕜 : Type*) [RCLike 𝕜] (X : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ (F : ℕ → Type u) (_ : ∀ n, NormedAddCommGroup (F n))
    (_ : ∀ n, NormedSpace 𝕜 (F n)),
    (∀ n, FiniteDimensional 𝕜 (F n)) ∧
    IsComplementedSubspace 𝕜 X (lp F 1)

/-- A `𝕜`-Banach space `P` is a completed projective tensor product `E ⊗̂_π F` if it admits a
contractive `𝕜`-bilinear map `ι : E →L[𝕜] F →L[𝕜] P` with the isometric universal property for
bounded `𝕜`-bilinear maps into arbitrary `𝕜`-Banach spaces `G`. -/
def IsProjectiveTensor.{u} (𝕜 : Type*) [RCLike 𝕜] (E F P : Type u)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P] : Prop :=
  ∃ ι : E →L[𝕜] F →L[𝕜] P,
    (∀ x y, ‖ι x y‖ ≤ ‖x‖ * ‖y‖) ∧
    ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
      (B : E →L[𝕜] F →L[𝕜] G),
      (∃! L : P →L[𝕜] G, ∀ x y, L (ι x y) = B x y) ∧
      ∀ L : P →L[𝕜] G, (∀ x y, L (ι x y) = B x y) → ‖L‖ ≤ ‖B‖

/-- The nonatomic part `Ω \ {ω | 0 < μ {ω}}` of a measure `μ` has strictly positive measure. -/
def HasPositiveNonatomicPart {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  0 < μ {ω : Ω | μ {ω} = 0}

private abbrev R8 := ENNReal
private abbrev NG := NormedAddCommGroup
private abbrev NS := NormedSpace
private abbrev CS := CompleteSpace
private abbrev RK := RCLike
private abbrev MS := MeasurableSpace
private abbrev FD := FiniteDimensional
private abbrev SF := SimpleFunc
private abbrev IE := IsomorphicallyEmbeds
private abbrev IC := IsComplementedSubspace
private abbrev IS := IsInStabilizationClass
private abbrev IP := IsProjectiveTensor
private abbrev TP := TensorProduct
private noncomputable abbrev uI := unitIntervalMeasure
private alias vO := Real.volume_Ioo
private alias vC := Real.volume_Ioc
private alias oZ := ENNReal.ofReal_zero
private alias o1 := ENNReal.ofReal_one
private alias oN := ENNReal.ofReal_natCast
private alias oF := ENNReal.ofReal_ne_top
private alias oL := ENNReal.ofReal_le_ofReal
private alias oJ := ENNReal.ofReal_lt_ofReal_iff
private alias oK := ENNReal.ofReal_lt_ofReal_iff_of_nonneg
private alias oC := ENNReal.ofReal_coe_nnreal
private alias oT := ENNReal.ofReal_toReal
private alias oM := ENNReal.ofReal_mul
private alias oA := ENNReal.ofReal_add
private alias oP := ENNReal.ofReal_pos
private alias oW := ENNReal.ofReal_rpow_of_nonneg
private alias oV := ENNReal.ofReal_inv_of_pos
private alias tN := ENNReal.toReal_nonneg
private alias tO := ENNReal.toReal_ofReal
private alias tM := ENNReal.toReal_mono
private alias tU := ENNReal.toReal_mul
private alias tA := ENNReal.toReal_add
private alias tR := ENNReal.toReal_rpow
private alias eR := ENNReal.rpow_le_rpow
private alias eT := ENNReal.tsum_le_tsum
private alias eS := ENNReal.tsum_mul_left
private alias eM := ENNReal.mul_ne_top
private alias eL := ENNReal.mul_lt_top
private alias rP := Real.rpow_nonneg
private alias rF := Real.rpow_pos_of_pos
private alias rQ := Real.sqrt_eq_rpow
private alias rN := Real.norm_of_nonneg
private alias rC := Real.rpow_natCast
private alias rL := Real.rpow_le_rpow
private alias rM := Real.rpow_mul
private alias rA := Real.rpow_add
private alias F9 := Real.mul_rpow
private alias rE := Real.rpow_le_rpow_of_exponent_le
private alias rG := Real.rpow_le_one_of_one_le_of_nonpos
private alias rO := RCLike.norm_ofReal
private alias F4 := enorm_eq_nnnorm
private alias sC := Finset.sum_congr
private alias sL := Finset.sum_le_sum
private alias sE := Finset.sum_eq_single
private alias sZ := Finset.sum_eq_zero
private alias sK := Finset.sum_const
private alias sA := Finset.sum_add_distrib
private alias sM := Finset.mul_sum
private alias sN := Finset.sum_mul
private alias sI := Finset.sum_insert
private alias sY := Finset.sum_empty
private alias sP := Finset.measurable_sum
private alias sG := Finset.sum_nonneg
private alias sO := Finset.single_le_sum
private alias sR := Finset.sum_range_succ
private alias sD := Finset.smul_sum
private alias mU := Finset.mem_univ
private alias mF := Finset.mem_range
private alias mJ := Finset.mem_Ico
private alias mB := Finset.mem_image
private alias mE := Finset.mem_image_of_mem
private alias mH := Finset.mem_filter
private alias mI := Finset.mem_insert_self
private alias mN := Finset.mem_insert_of_mem
private alias cU := Finset.card_univ
private alias cF := Finset.card_fin
private alias cJ := Finset.card_image_of_injective
private alias mY := memLp_one_iff_integrable
private alias F3 := eLpNorm_one_eq_lintegral_enorm
private alias fB := hasFiniteIntegral_iff_enorm
private alias F7 := Set.indicator_of_notMem
private alias iM := Set.indicator_of_mem
private alias iP := Set.indicator_apply
private alias iF := indicatorConstLp_coeFn
private alias lA := Lp.aestronglyMeasurable
private alias lP := Lp.memLp
private alias lE := Lp.ext_iff
private alias lD := Lp.norm_def
private alias lT := Lp.norm_toLp
private alias lB := Lp.coeFn_add
private alias lS := Lp.coeFn_smul
private alias lZ := Lp.coeFn_zero
private alias lW := lp.norm_eq_tsum_rpow
private alias mK := measurable_const
private alias mO := measurableSet_Ioo
private alias mG := measurableSet_Ioi
private alias mQ := measurableSet_Iic
private alias mV := measurableSet_lt
private alias mD := Measurable.of_discrete
private alias m1 := measurable_fst
private alias m2 := measurable_snd
private alias mT := measure_ne_top
private alias mM := measure_mono
private alias mX := measure_empty
private alias mA := measure_mono_null
private alias aK := AEEqFun.coeFn_mk
private alias aB := AEEqFun.coeFn_add
private alias aS := AEEqFun.coeFn_smul
private alias aA := ae_of_all
private alias aR := ae_restrict_mem
private alias lG := setLIntegral_congr_fun
private alias lK := setLIntegral_const
private alias lI := lintegral_indicator
private alias lM := lintegral_mono
private alias lC := lintegral_congr
private alias lH := lintegral_congr_ae
private alias lJ := lintegral_const_mul
private alias lF := lintegral_finsetSum
private alias lU := lintegral_iUnion
private alias lO := ofReal_integral_eq_lintegral_ofReal
private alias F8 := integrable_finsetSum
private alias iJ := integral_finsetSum
private alias iK := integral_const_mul
private alias qF := Measure.quasiMeasurePreserving_fst
private alias qS := Measure.quasiMeasurePreserving_snd
private alias rS := Measure.restrict_apply
private alias rV := Measure.restrict_apply_univ
private alias cS := Measure.count_apply_finset
private alias tP := Metric.tendsto_atTop
private alias gL := mul_le_mul_of_nonneg_left
private alias gR := mul_le_mul_of_nonneg_right
private alias gN := mul_nonneg
private alias F5 := mul_le_mul_right
private alias nN := norm_nonneg
private alias nS := norm_sum_le
private alias nA := norm_add_le
private alias nM := nsmul_eq_mul
private alias qM := smul_eq_mul
private alias z1 := zero_lt_one
private alias z0 := zero_le_one
private alias z2 := zero_le_two
private alias lX := lt_of_le_of_lt
private alias lY := lt_of_lt_of_le
private alias nT := ne_top_of_le_ne_top
private alias pM := mem_ofPred_eq
private alias F6 := Set.mem_singleton_iff
private alias uM := Set.mem_iUnion
private alias dL := Set.disjoint_left
private alias sU := Set.subset_univ
private alias cA := Nat.cast_nonneg
private alias cP := Nat.cast_pos
private alias oD := one_div_pos
private alias pA := Pi.add_apply
private alias pS := Pi.smul_apply
private alias aN := abs_of_nonneg
private alias aP := abs_of_pos
private alias lV := LinearIsometryEquiv.norm_map
private alias u1 := one_mul
private alias u2 := mul_one
private alias u3 := mul_zero
private alias u4 := mul_assoc
private alias u5 := mul_comm
private alias u6 := mul_left_comm
private alias u7 := mul_pos
private alias u8 := add_le_add_right
private alias u9 := add_le_add
private alias u0 := add_zero
private alias v1 := sub_zero
private alias v2 := sub_eq_add_neg
private alias v3 := one_div
private alias v4 := div_pos
private alias v5 := div_le_one
private alias v6 := half_pos
private alias v7 := sq_nonneg
private alias v8 := le_antisymm
private alias v9 := le_rfl
private alias v0 := le_of_eq
private alias x1 := le_max_right
private alias x2 := le_max_left
private alias x3 := min_le_right
private alias x4 := min_le_left
private alias x5 := if_pos
private alias x6 := if_neg
private alias x7 := dif_pos
private alias x8 := congrArg
private alias x0 := coe_nnnorm
private alias y1 := norm_mul
private alias y2 := norm_zero
private alias y3 := norm_smul
private alias y4 := norm_sub_rev
private alias y5 := dist_eq_norm
private alias y6 := integral_nonneg
private alias y7 := integral_mono
private alias y8 := integral_indicator_const
private alias y9 := integral_norm_eq_lintegral_enorm
private alias y0 := integrableOn_const
private alias q1 := lintegral_mono_set
private alias q2 := setLIntegral_mono'
private alias q3 := lintegral_lintegral_swap
private alias q4 := lintegral_const_mul'
private alias q5 := measure_congr
private alias q6 := measure_iUnion_fintype_le
private alias q7 := Measure.isProbabilityMeasure_map_iff
private alias q8 := exists_nat_one_div_lt
private alias q9 := ENNReal.one_ne_top
private alias q0 := ENNReal.ofReal_sum_of_nonneg
private alias j1 := ENNReal.ofReal_tsum_of_nonneg
private alias j2 := ENNReal.add_ne_top
private alias j3 := ENNReal.ofReal_le_ofReal_iff
private alias j4 := ENNReal.toReal_pos
private alias j5 := ENNReal.measurable_ofReal
private alias j6 := Fintype.card_fin
private alias j7 := MeasurableSet.singleton
private alias j8 := Filter.Eventually.of_forall
private alias j9 := Real.rpow_one
private alias j0 := Real.dist_eq
private alias A1 := Real.sqrt_le_sqrt
private alias A2 := Real.sqrt_nonneg
private alias A3 := zpow_le_zpow_right₀
private alias A4 := pow_le_pow_left₀
private alias A5 := zpow_pos
private alias A6 := le_add_of_nonneg_right
private alias A7 := lt_add_of_pos_right
private alias A8 := Set.inter_eq_self_of_subset_left
private alias A9 := Set.Ioo_subset_Ioi_self
private alias A0 := Set.Ioo_subset_Ioo_right
private alias B1 := tendsto_nhds_unique
private alias B2 := tendsto_finsetSum
private alias B3 := Finset.sum_coe_sort
private alias B4 := Finset.aemeasurable_fun_sum
private alias B5 := Finset.aestronglyMeasurable_fun_sum
private alias B6 := Finset.sum_image
private alias B7 := Finset.sum_le_sum_of_subset_of_nonneg
private alias B8 := Finset.sum_comm
private alias B9 := Finset.sum_range_add_sum_Ico
private alias B0 := Finset.card_range
private alias C1 := norm_indicator_le_norm_self
private alias C2 := UniformSpace.Completion.coe_add
private alias C4 := UniformSpace.Completion.norm_coe
private alias C5 := eq_or_lt_of_le
private alias C6 := Nat.cast_add_one_pos
private alias C7 := Nat.add_le_add_right
private alias C8 := zero_lt_two'
private alias C9 := RingHom.id_apply
private alias C0 := ContinuousLinearMap.comp_apply
private alias D1 := ContinuousLinearMap.opNorm_le_bound
private alias D2 := ContinuousLinearMap.id_apply
private alias D3 := add_left_injective
private alias D4 := AEEqFun.coeFn_zero
private alias D5 := LinearMap.coe_mk
private alias D6 := AddHom.coe_mk
private alias D7 := LinearMap.mkContinuous_norm_le
private alias D8 := le_of_forall_pos_le_add
private alias D9 := Lp.simpleFunc.toSimpleFunc_eq_toFun
private alias D0 := intervalIntegral.integral_of_le
private alias E1 := map_sum
private alias E2 := Function.comp_apply
private alias E3 := mul_lt_mul_of_pos_right
private alias E4 := not_lt
private alias E5 := norm_pos_iff
private alias E6 := Nat.pair_eq_pair
private alias E7 := measurable_id
private abbrev MT {X : Type*} [MS X] := @MeasurableSet X _
private abbrev Mb {X Y : Type*} [MS X] [MS Y] := @Measurable X Y _ _
private abbrev AM {X Y : Type*} [MS X] [TopologicalSpace Y]
 [TopologicalSpace.PseudoMetrizableSpace Y] (f : X → Y) (u : Measure X) :=
 AEStronglyMeasurable f u
private abbrev PM {X : Type*} {m : MS X} := @IsProbabilityMeasure X m
private abbrev Ig {X Y : Type*} [MS X] [NG Y] (f : X → Y) (u : Measure X) := Integrable f u
private abbrev Sm {X Y : Type*} [AddCommMonoid X] [TopologicalSpace X] := @Summable X Y _ _
private abbrev IL {X : Type*} [MS X] := @IsLorentzSpace X _
private noncomputable abbrev dR {X K : Type*} [MS X] [NG K] := @decreasingRearrangement X K _ _
private noncomputable abbrev eN {X K : Type*} [MS X] [NG K] := @eLorentzNorm X K _ _
private abbrev R := ℝ
private alias G0 := ENNReal.ofReal_lt_top
private alias G1 := ENNReal.coe_ne_top
private alias G2 := ENNReal.coe_lt_top
private alias G3 := ENNReal.ofReal_pow
private alias G4 := ENNReal.mul_top
private alias G5 := ENNReal.top_rpow_of_pos
private alias G6 := ENNReal.sum_lt_top
private alias G7 := lintegral_biUnion_finset
private alias G8 := aestronglyMeasurable_const
private alias G9 := Summable.tsum_le_tsum
private alias H0 := Summable.of_norm
private alias H1 := UniformSpace.Completion.coe_smul
private alias H2 := LinearMap.mkContinuous₂_norm_le
private alias H3 := eq_empty_iff_forall_notMem
private alias H4 := add_pos_of_pos_of_nonneg
private alias H5 := le_mul_of_one_le_right
private alias H6 := mul_div_cancel₀
private alias H7 := inv_mul_cancel₀
private alias H8 := norm_tsum_le_tsum_norm
private alias H9 := measurableEmbedding_embeddingReal
private alias I0 := Finset.sum_sub_distrib
private alias I1 := Finset.sum_filter
private alias I2 := Finset.disjoint_left
private alias I3 := sub_nonneg
private alias Ga := Set.indicator_of_notMem
private alias Gb := ENNReal.toReal_zero
private alias Gc := ENNReal.toReal_one
private alias Ge := Nat.le_succ
private alias Gf := Finset.le_sup
private alias Gg := Fin.sum_univ_castSucc
private alias Gh := AEEqFun.coeFn_sub
private alias Gi := Real.rpow_le_rpow_of_nonpos
private alias Gj := Finset.add_sum_erase
private alias Gk := Fintype.card_coe
private alias Gl := ENNReal.toReal_sum
private alias Gm := ENNReal.lintegral_mul_le_Lp_mul_Lq
private alias Gn := Finset.sum_Ico_succ_top
private alias Go := Nat.cast_pow
private alias Gp := Nat.cast_ofNat
private alias Gq := Nat.succ_le_of_lt
private alias Gr := Fin.sum_univ_succ
private alias Gs := ENNReal.mul_inv_cancel
private alias Gt := Measure.restrict_univ
private alias Gu := Nat.lt_succ_self
private alias Gv := Finset.sum_mul_sq_le_sq_mul_sq
private alias Gw := ContinuousLinearMap.flip_apply
open Real
open ENNReal (ofReal)
open Real (sqrt log)
private instance : Fact (1 ≤ (1 : R8)) := ⟨le_rfl⟩
private instance : PM uI := ⟨by simp [unitIntervalMeasure]⟩
private lemma aa {X K : Type*} [MS X] [NG K] (u : Measure X) (f : X → K) : Antitone (dR u f) := by
 intro t1 t2 ht; apply sInf_le_sInf; intro s hs; exact hs.trans (oL ht)
private lemma ab {X K : Type*} [MS X] [NG K] (u : Measure X) (f : X → K) : Mb (dR u f) :=
 (aa u f).measurable
private lemma ac {X K : Type*} [MS X] [NG K] {u : Measure X} {f g : X → K} (h6 : f =ᵐ[u] g) :
 dR u f = dR u g := by
 funext t
 simp only [decreasingRearrangement]; congr 1; ext s
 have a : ({x : X | s < (‖f x‖₊ : R8)} : Set X) =ᵐ[u] {x : X | s < (‖g x‖₊ : R8)} :=
  h6.mono fun x hx => by change (s < _) = (s < _); rw [hx]
 simp only [pM,q5 a]
private lemma ad {X 𝕜1 𝕜2 : Type*} [MS X] [NG 𝕜1] [NG 𝕜2] {u : Measure X} {f : X → 𝕜1} {g : X → 𝕜2}
 (h6 : ∀ᵐ x ∂u, ‖f x‖ ≤ ‖g x‖) (t : R) :
 dR u f t ≤ dR u g t := by
 apply sInf_le_sInf
 intro s hs; refine le_trans ?_ (pM.mp hs); apply measure_mono_ae; filter_upwards [h6] with x hx a
 exact lY a (ENNReal.coe_le_coe.mpr (by exact_mod_cast hx))
private lemma af {X K : Type*} [MS X] [NG K] (u : Measure X) (f : X → K) :
 dR u (fun x => ‖f x‖) = dR u f := by
 funext t
 simp [decreasingRearrangement]
private lemma ag {X K : Type*} [MS X] [NG K] (u : Measure X) (t : R) : dR u (0 : X → K) t = 0 := by
 refine v8 ?_ bot_le
 apply sInf_le
 simp
private lemma ah {X K : Type*} [MS X] [NG K] (u : Measure X) (f : X → K) {t : R}
 (ht : u univ ≤ ofReal t) :
 dR u f t = 0 := by
 refine v8 ?_ bot_le
 apply sInf_le
 exact (mM (sU _)).trans ht
private lemma ai {X K : Type*} [MS X] [NG K] (v : Measure X) (f : X → K) {t : R} (s : R8) :
 s < dR v f t ↔ ofReal t < v {x : X | s < (‖f x‖₊ : R8)} := by
 constructor
 · intro h
   by_contra w
   exact not_le_of_gt h (sInf_le (E4.mp w))
 · intro h
   have e : s ≠ ⊤ := by intro j; rw [j] at h; simp at h
   lift s to NNReal using e
   have a : {x : X | (s : R8) < (‖f x‖₊ : R8)} =
    ⋃ n : ℕ, {x : X | ((s : R8) + ((n : R8) + 1)⁻¹) < (‖f x‖₊ : R8)} := by
    ext x
    simp only [pM,uM]; constructor
    · intro hx
      obtain ⟨d,c,r⟩ : ∃ d : R8, 0 < d ∧ (s : R8) + d < (‖f x‖₊ : R8) := by
       obtain ⟨m,p,y⟩ := exists_between hx; refine ⟨m - s,tsub_pos_of_lt p,?_⟩
       rwa [add_tsub_cancel_of_le p.le]
      obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt c.ne'; refine ⟨n,lX (u8 ?_ _) r⟩
      have h1 : ((n : R8) + 1)⁻¹ ≤ (n : R8)⁻¹ := ENNReal.inv_le_inv.mpr (le_self_add)
      exact h1.trans hn.le
    · rintro ⟨n,hn⟩
      exact lX le_self_add hn
   have i : Monotone fun n : ℕ => {x : X | ((s : R8) + ((n : R8) + 1)⁻¹) < (‖f x‖₊ : R8)} := by
    intro m n q x hx; refine pM.mpr (lX ?_ (pM.mp hx)); exact u8
     (ENNReal.inv_le_inv.mpr (add_le_add_left (Nat.cast_le.mpr q) 1)) (s : R8)
   have l : v {x : X | (s : R8) < (‖f x‖₊ : R8)} =
    ⨆ n : ℕ, v {x : X | ((s : R8) + ((n : R8) + 1)⁻¹) < (‖f x‖₊ : R8)} := by
    rw [a,i.measure_iUnion]
   rw [l,lt_iSup_iff] at h; obtain ⟨n,hn⟩ := h
   have k : (0 : R8) < ((n : R8) + 1)⁻¹ := ENNReal.inv_pos.mpr
    (j2.mpr ⟨ENNReal.natCast_ne_top n,q9⟩)
   have b : (s : R8) < (s : R8) + ((n : R8) + 1)⁻¹ := ENNReal.lt_add_right G1 k.ne'
   refine lY b (le_sInf fun u hu => ?_)
   by_contra g
   push Not at g
   have o : {x : X | ((s : R8) + ((n : R8) + 1)⁻¹) < (‖f x‖₊ : R8)} ⊆
    {x : X | u < (‖f x‖₊ : R8)} := fun x hx => g.trans hx
   exact not_le_of_gt hn ((mM o).trans (pM.mp hu))
private lemma aj {X K : Type*} [MS X] [NG K] (u : Measure X) (p : R) (f : X → K) : eN u p 1 f = ∫⁻ t
 in Ioi (0 : R), ofReal (t ^ (1 / p - 1)) * dR u f t := by
 simp only [eLorentzNorm,div_one,ENNReal.rpow_one]; refine lG mG fun t ht => ?_
 have a : 0 < t := ht; have b : ofReal t ≠ 0 := (oP.mpr a).ne'
 have c : ofReal t ≠ ⊤ := oF; rw [div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv]
 congr 1; rw [← ENNReal.ofReal_div_of_pos a,rpow_sub a,j9]
private lemma ak {X K : Type*} [MS X] [NG K] {u : Measure X} (p q : R) {f g : X → K}
 (h6 : f =ᵐ[u] g) :
 eN u p q f = eN u p q g := by
 simp only [eLorentzNorm,ac h6]
private lemma al {X 𝕜1 𝕜2 : Type*} [MS X] [NG 𝕜1] [NG 𝕜2] {u : Measure X} (p : R) {f : X → 𝕜1}
 {g : X → 𝕜2}
 (h6 : ∀ᵐ x ∂u, ‖f x‖ ≤ ‖g x‖) :
 eN u p 1 f ≤ eN u p 1 g := by
 simp only [aj]; exact lM fun t => F5 (ad h6 t) _
private lemma am {X K : Type*} [MS X] [NG K] (u : Measure X) (p : R) :
 eN u p 1 (0 : X → K) = 0 := by
 simp [aj,ag]
private lemma an {X K : Type*} [MS X] [NG K] (u : Measure X) (p : R) (f : X → K) :
 eN u p 1 (-f) = eN u p 1 f := by
 have h : dR u (-f) = dR u f := by funext t; simp [decreasingRearrangement]
 simp [aj,h]
private lemma ao {X K : Type*} [MS X] [NormedField K] (m : Measure X) (c : K) (f : X → K) (t : R) :
 dR m (c • f) t = (‖c‖₊ : R8) * dR m f t := by
 by_cases hc : c = 0
 · subst hc
   simp [ag]
 · have b : (0 : NNReal) < ‖c‖₊ := nnnorm_pos.mpr hc
   have d : (‖c‖₊ : R8) ≠ 0 := ENNReal.coe_ne_zero.mpr b.ne'
   have a : (‖c‖₊ : R8) ≠ ⊤ := G1; apply v8
   · refine le_of_forall_lt fun u hu => ?_
     rw [ai] at hu; have g : {x : X | u < (‖(c • f) x‖₊ : R8)} =
      {x : X | u / (‖c‖₊ : R8) < (‖f x‖₊ : R8)} := by
      ext x
      simp only [pM,pS,nnnorm_smul,ENNReal.coe_mul]
      rw [ENNReal.div_lt_iff (Or.inl d) (Or.inl a),u5]
     rw [g,← ai] at hu; exact (ENNReal.div_lt_iff (Or.inl d) (Or.inl a)).mp hu |>.trans_eq (u5 _ _)
   · refine le_of_forall_lt fun u hu => ?_
     have e : u / (‖c‖₊ : R8) < dR m f t := by
      rw [ENNReal.div_lt_iff (Or.inl d) (Or.inl a),u5]; exact hu
     rw [ai] at e ⊢; convert e using 2; ext x
     simp only [pM,pS,nnnorm_smul,ENNReal.coe_mul]; rw [ENNReal.div_lt_iff (Or.inl d) (Or.inl a),u5]
private lemma ap {X K : Type*} [MS X] [NormedField K] (u : Measure X) (p : R) (c : K) (f : X → K) :
 eN u p 1 (c • f) = (‖c‖₊ : R8) * eN u p 1 f := by
 simp only [aj,ao]; rw [← q4]
 · refine lC fun t => by ring
 · exact G1
private lemma aq {a : R} (ha : 0 < a) (d : R8) : (∫⁻ t in Ioi (0 : R),
  (if ofReal t < d then ofReal (t ^ (a - 1)) else 0)) =
  ofReal a⁻¹ * d ^ a := by
 have f : ∀ r : R, 0 < r → (∫⁻ t in Ioo (0 : R) r, ofReal (t ^ (a - 1))) =
   ofReal (a⁻¹ * r ^ a) := by
  intro r hr; have m : IntervalIntegrable (fun t : R => t ^ (a - 1)) volume 0 r :=
   intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have p : ∀ᵐ t ∂(volume.restrict (Ioo (0 : R) r)), 0 ≤ t ^ (a - 1) := (aR mO).mono
   fun t ht => rP ht.1.le _
  rw [← lO (m.1.mono_set Ioo_subset_Ioc_self) p, ← integral_Ioc_eq_integral_Ioo,
   ← D0 hr.le, integral_rpow (Or.inl (by linarith))]
  simp [Real.zero_rpow ha.ne',div_eq_inv_mul]
 rcases eq_or_ne d 0 with rfl | o
 · simp [ENNReal.zero_rpow_of_pos ha]
 rcases eq_or_ne d ⊤ with rfl | k
 · rw [G5 ha,G4 (oP.mpr (inv_pos.mpr ha)).ne']
   rw [eq_top_iff]; refine le_of_forall_lt fun b hb => ?_; lift b to NNReal using hb.ne_top
   have e : 0 < a⁻¹ := inv_pos.mpr ha; set r : R := ((a * ((b : R) + 1)) ^ a⁻¹) + 1
   have c : 0 < r := by positivity
   have q : ofReal (a⁻¹ * r ^ a) ≤ ∫⁻ t in Ioi (0 : R),
     (if ofReal t < ⊤ then ofReal (t ^ (a - 1)) else 0) := by
    rw [← f r c]; simpa [ENNReal.ofReal_lt_top] using q1 (A9)
   refine lY ?_ q
   rw [← oC]; apply (oK (NNReal.coe_nonneg b)).mpr; have g : 0 < a * ((b : R) + 1) := by positivity
   have i : (a * ((b : R) + 1)) ^ a⁻¹ ≤ r := A6 z0; have s : a * ((b : R) + 1) ≤ r ^ a := by
    calc a * ((b : R) + 1) = ((a * ((b : R) + 1)) ^ a⁻¹) ^ a := by
          rw [← rM g.le,H7 ha.ne',j9]
      _ ≤ r ^ a := rL (by positivity) i ha.le
   have u : (b : R) + 1 ≤ a⁻¹ * r ^ a := by
    calc (b : R) + 1 = a⁻¹ * (a * ((b : R) + 1)) := by field_simp
      _ ≤ a⁻¹ * r ^ a := gL s e.le
   linarith
 · set r : R := d.toReal
   have c : 0 < r := j4 o k; have j : d = ENNReal.ofReal r := (oT k).symm
   have l : (∫⁻ t in Ioi (0 : R), (if ofReal t < d then ofReal (t ^ (a - 1)) else 0)) =
    ∫⁻ t in Ioo (0 : R) r, ofReal (t ^ (a - 1)) := by
    rw [← lI mG,← lI mO]; refine lC fun t => ?_; by_cases ht : 0 < t
    · simp only [iM (mem_Ioi.mpr ht),j,oJ c,mem_Ioo,ht,true_and,iP]
    · have n : t ∉ Ioo (0 : R) r := fun h => ht h.1
      simp [mem_Ioi.not.mpr ht,n]
   rw [l,f r c,oM (inv_nonneg.mpr ha.le),j,ENNReal.ofReal_rpow_of_pos c]
private lemma ar {X K : Type*} [MS X] [NG K] (m : Measure X) {p : R} (hp : 0 < p) (f : X → K) :
 eN m p 1 f = ofReal p * ∫⁻ s in Ioi (0 : R), m {x : X | ofReal s < (‖f x‖₊ : R8)} ^ (1 / p) := by
 have ha : 0 < 1 / p := oD.mpr hp; have b : ∀ u : R8,
  u = ∫⁻ s in Ioi (0 : R), (if ofReal s < u then (1 : R8) else 0) := by
  intro u; simpa [one_div,inv_one,ENNReal.rpow_one] using (aq z1 u).symm
 rw [aj]; have h1 : (∫⁻ t in Ioi (0 : R), ofReal (t ^ (1 / p - 1)) * dR m f t) = ∫⁻ t in Ioi
  (0 : R), ∫⁻ s in Ioi (0 : R), (if ofReal s < dR m f t then ofReal (t ^ (1 / p - 1)) else 0) := by
  refine lG mG fun t _ => ?_
  conv_lhs => rw [b (dR m f t)]
  rw [← q4 _ _ oF]; refine lG mG fun s _ => ?_; split_ifs <;> simp
 rw [h1]; have a : Mb fun q : R × R =>
  if ofReal q.2 < dR m f q.1 then ofReal (q.1 ^ (1 / p - 1)) else 0 :=
  Measurable.ite (mV (j5.comp m2) ((ab m f).comp m1)) (j5.comp ((m1.pow_const _))) mK
 rw [q3 a.aemeasurable]; have h2 : (∫⁻ s in Ioi (0 : R), ∫⁻ t in Ioi (0 : R),
  (if ofReal s < dR m f t then ofReal (t ^ (1 / p - 1)) else 0)) =
  ∫⁻ s in Ioi (0 : R), ofReal p * m {x : X | ofReal s < (‖f x‖₊ : R8)} ^ (1 / p) := by
  refine lG mG fun s _ => ?_
  have c : (∫⁻ t in Ioi (0 : R), (if ofReal s < dR m f t then ofReal (t ^ (1 / p - 1)) else 0)) =
   ∫⁻ t in Ioi (0 : R), (if ofReal t < m {x : X | ofReal s < (‖f x‖₊ : R8)}
     then ofReal (t ^ (1 / p - 1)) else 0) :=
   lG mG fun t _ => by simp only [ai]
  rw [c,aq ha,v3,inv_inv]
 rw [h2,q4 _ _ oF]
private lemma as {X K : Type*} [MS X] [NormedField K] (u : Measure X) {p : R} (hp : 0 < p)
 (E : Set X) (c : K) :
 eN u p 1 (E.indicator fun _ => c) = ofReal p * (‖c‖₊ : R8) * u E ^ (1 / p) := by
 by_cases hc : c = 0
 · subst hc
   have h0 : (E.indicator fun _ : X => (0 : K)) = 0 := by ext x; simp
   simp [h0,am]
 · have b : 0 < ‖c‖ := E5.mpr hc
   rw [ar u hp]; have e : (∫⁻ s in Ioi (0 : R), u
    {x : X | ofReal s < (‖E.indicator (fun _ => c) x‖₊ : R8)} ^ (1 / p)) =
    ∫⁻ s in Ioo (0 : R) ‖c‖, u E ^ (1 / p) := by
    rw [← lI mG,← lI mO]; refine lC fun s => ?_; by_cases hs : 0 < s
    · rw [iM (mem_Ioi.mpr hs)]
      by_cases a : s < ‖c‖
      · rw [iM (show s ∈ Ioo (0 : R) ‖c‖ from ⟨hs,a⟩)]
        have d : {x : X | ofReal s < (‖E.indicator (fun _ => c) x‖₊ : R8)} = E := by
         ext x
         by_cases hx : x ∈ E
         · simp only [pM,iM hx,hx,iff_true]
           rw [← oC,x0]; exact oJ b |>.mpr a
         · simp [hx]
        rw [d]
      · rw [F7 (show s ∉ Ioo (0 : R) ‖c‖ from fun h => a h.2)]
        have d : {x : X | ofReal s < (‖E.indicator (fun _ => c) x‖₊ : R8)} = ∅ := by
         ext x
         by_cases hx : x ∈ E
         · simp only [pM,iM hx,mem_empty_iff_false,iff_false,E4]
           rw [← oC,x0]; exact oL (E4.mp a)
         · simp [hx]
        rw [d,mX,ENNReal.zero_rpow_of_pos (oD.mpr hp)]
    · have f : s ∉ Ioo (0 : R) ‖c‖ := fun h => hs h.1
      simp [mem_Ioi.not.mpr hs,f]
   rw [e, lK, vO, v1, show ofReal ‖c‖ = (‖c‖₊ : R8) by rw [← x0,oC]]
   ring
private lemma au {X K : Type*} [MS X] [NG K] (m : Measure X) {p : R} (hp : 0 < p) (f : X → K)
 {s : R} (hs : 0 < s) :
 ofReal (p * s) * m {x : X | ofReal s < (‖f x‖₊ : R8)} ^ (1 / p) ≤ eN m p 1 f := by
 rw [ar m hp,oM hp.le,u4]; refine F5 ?_ _
 calc ofReal s * m {x : X | ofReal s < (‖f x‖₊ : R8)} ^ (1 / p)
   = ∫⁻ u in Ioo (0 : R) s, m {x : X | ofReal s < (‖f x‖₊ : R8)} ^ (1 / p) := by
       rw [lK,vO,v1,u5]
   _ ≤ ∫⁻ u in Ioo (0 : R) s, m {x : X | ofReal u < (‖f x‖₊ : R8)} ^ (1 / p) := by
       refine q2 mO fun u hu => ?_
       refine eR (mM fun x hx => ?_) (oD.mpr hp).le
       exact (oJ hs |>.mpr hu.2).trans hx
   _ ≤ ∫⁻ u in Ioi (0 : R), m {x : X | ofReal u < (‖f x‖₊ : R8)} ^ (1 / p) := q1 A9
private lemma av {X K : Type*} [MS X] [NG K] (u : Measure X) {p : R} (hp : 0 < p) (f : X → K) :
 eN u p 1 f = 0 ↔ f =ᵐ[u] 0 := by
 constructor
 · intro h0
   have b : ∀ n : ℕ, u {x : X | ofReal ((n : R) + 1)⁻¹ < (‖f x‖₊ : R8)} = 0 := by
    intro n; have hs : 0 < ((n : R) + 1)⁻¹ := by positivity
    have d := au u hp f hs; rw [h0,nonpos_iff_eq_zero,mul_eq_zero] at d
    have i : ofReal (p * ((n : R) + 1)⁻¹) ≠ 0 := (oP.mpr (u7 hp hs)).ne'
    have e := d.resolve_left i; exact (ENNReal.rpow_eq_zero_iff.mp e).elim (fun h => h.1)
     (fun h => absurd h.2 (E4.mpr (oD.mpr hp).le))
   have c : {x : X | f x ≠ 0} = ⋃ n : ℕ, {x : X | ofReal ((n : R) + 1)⁻¹ < (‖f x‖₊ : R8)} := by
    ext x
    simp only [pM,uM]; constructor
    · intro hx
      have a : 0 < ‖f x‖ := E5.mpr hx; obtain ⟨n,hn⟩ := q8 a; refine ⟨n,?_⟩
      rw [← oC,x0]; refine oJ a |>.mpr ?_; simpa [one_div] using hn
    · rintro ⟨n,hn⟩ g
      simp [g] at hn
   refine ae_iff.mpr ?_
   exact mA (fun x hx => c ▸ pM.mpr hx) (measure_iUnion_null b)
 · intro h0
   rw [ak p 1 h0,am]
private lemma aw {X : Type*} [MS X] (v : Measure X) {p : R} (hp : 0 < p) {g : ℕ → X → R8}
 (h6 : ∀ x, Monotone fun n => g n x)
 (h7 : ∀ x, (⨆ n, g n x) ≠ ⊤) :
 eN v p 1 (fun x => (⨆ n, g n x).toReal) = ⨆ n, eN v p 1 (fun x => (g n x).toReal) := by
 have c : ∀ n x, g n x ≠ ⊤ := fun n x l => h7 x (eq_top_iff.mpr (l ▸ le_iSup (fun k => g k x) n))
 have d : ∀ (u : X → R8), (∀ x, u x ≠ ⊤) → ∀ s : R, {x : X | ofReal s < (‖(u x).toReal‖₊ : R8)} =
   {x : X | ofReal s < u x} := by
  intro u hu s; ext x; simp only [pM,← oC,x0,rN tN,oT (hu x)]
 simp only [ar v hp]; rw [← ENNReal.mul_iSup]; congr 1; have h : Monotone fun (n : ℕ) (s : R) =>
  v {x : X | ofReal s < (‖(g n x).toReal‖₊ : R8)} ^ (1 / p) := by
  intro m n b s; refine eR (mM fun x hx => ?_) (oD.mpr hp).le
  rw [d _ (c m) s] at hx; rw [d _ (c n) s]; exact lY hx (h6 x b)
 have f : ∀ n, AEMeasurable (fun s : R => v {x : X | ofReal s < (‖(g n x).toReal‖₊ : R8)} ^ (1 / p))
  (volume.restrict (Ioi (0 : R))) := by
  intro n; have j : Antitone fun s : R =>
   v {x : X | ofReal s < (‖(g n x).toReal‖₊ : R8)} ^ (1 / p) := fun s1 s2 hs =>
   eR (mM fun x hx => lX (oL hs) hx) (oD.mpr hp).le
  exact j.measurable.aemeasurable
 rw [← lintegral_iSup' f (aA _ fun s m n b => h b s)]; refine lG mG fun s hs => ?_
 have i : 0 < s := hs; have _ := i; rw [d _ h7 s]; conv_rhs => arg 1; ext n; rw [d _ (c n) s]
 have e : {x : X | ofReal s < ⨆ n, g n x} = ⋃ n, {x : X | ofReal s < g n x} := by
  ext x; simp [lt_iSup_iff]
 have a : Monotone fun n => {x : X | ofReal s < g n x} := fun m n b x hx => lY hx (h6 x b)
 rw [e,a.measure_iUnion]; exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
  (tendsto_atTop_iSup fun m n b => mM (a b))
  |> B1 (tendsto_atTop_iSup fun m n b => eR (mM (a b)) (oD.mpr hp).le) |>.symm
private lemma ax {X K : Type*} [MS X] [NG K] [MS K] [OpensMeasurableSpace K] (m : Measure X)
 [SFinite m] {f : X → K} (hf : AEMeasurable f m)
 {E : Set X} (hE : MT E) {a : R} (ha : 0 < a) (hμE : m E ≤ ofReal a) :
 (∫⁻ x in E, (‖f x‖₊ : R8) ∂m) ≤ ∫⁻ t in Ioo (0 : R) a, dR m f t := by
 have j : ∀ u : R8, u = ∫⁻ s in Ioi (0 : R), (if ofReal s < u then (1 : R8) else 0) := fun u =>
  by simpa [one_div,inv_one,ENNReal.rpow_one] using (aq z1 u).symm
 have y : (∫⁻ x in E, (‖f x‖₊ : R8) ∂m) ≤ ∫⁻ s in Ioi (0 : R), min (ofReal a)
   (m {x : X | ofReal s < (‖f x‖₊ : R8)}) := by
  set f' := hf.mk f
  have w : Mb (fun x => (‖f' x‖₊ : R8)) := hf.measurable_mk.nnnorm.coe_nnreal_ennreal
  have e : (∫⁻ x in E, (‖f x‖₊ : R8) ∂m) = ∫⁻ x in E, (‖f' x‖₊ : R8) ∂m :=
   setLIntegral_congr_fun_ae hE (hf.ae_eq_mk.mono fun x hx _ => by dsimp [f']; rw [hx])
  rw [e]; have h1 : (∫⁻ x in E, (‖f' x‖₊ : R8) ∂m) =
   ∫⁻ x in E, (∫⁻ s in Ioi (0 : R), if ofReal s < (‖f' x‖₊ : R8) then (1 : R8) else 0) ∂m :=
   lC fun x => j _
  rw [h1]; have o : Mb fun q : X × R => if ofReal q.2 < (‖f' q.1‖₊ : R8) then (1 : R8) else 0 :=
   Measurable.ite (mV (j5.comp m2) (w.comp m1)) mK mK
  rw [q3 o.aemeasurable]; refine q2 mG fun s _ => ?_
  have A : MT {x : X | ofReal s < (‖f' x‖₊ : R8)} := mV mK w
  have p : (∫⁻ x in E, (if ofReal s < (‖f' x‖₊ : R8) then (1 : R8) else 0) ∂m) =
   m (E ∩ {x : X | ofReal s < (‖f' x‖₊ : R8)}) := by
   calc (∫⁻ x in E, (if ofReal s < (‖f' x‖₊ : R8) then (1 : R8) else 0) ∂m)
     = ∫⁻ x in E, ({x : X | ofReal s < (‖f' x‖₊ : R8)}.indicator 1) x ∂m :=
         lC fun x => by simp [Set.indicator_apply]
     _ = (m.restrict E) {x : X | ofReal s < (‖f' x‖₊ : R8)} := lintegral_indicator_one A
     _ = m (E ∩ {x : X | ofReal s < (‖f' x‖₊ : R8)}) := by
         rw [rS A,inter_comm]
  have C : m {x : X | ofReal s < (‖f' x‖₊ : R8)} = m {x : X | ofReal s < (‖f x‖₊ : R8)} :=
   q5 (hf.ae_eq_mk.symm.mono fun x hx => propext ⟨fun h => by
     have h' : ofReal s < (‖hf.mk f x‖₊ : R8) := pM.mp h; rw [hx] at h'; exact pM.mpr h',
     fun h => by have h' : ofReal s < (‖f x‖₊ : R8) := pM.mp h; rw [← hx] at h'; exact pM.mpr h'⟩)
  rw [p]; exact le_min ((mM inter_subset_left).trans hμE)
   ((mM inter_subset_right).trans_eq C)
 refine y.trans (v0 ?_)
 have B : (∫⁻ t in Ioo (0 : R) a, dR m f t) = ∫⁻ t in Ioo (0 : R) a, ∫⁻ s in Ioi (0 : R),
   (if ofReal s < dR m f t then (1 : R8) else 0) :=
  lC fun t => j (dR m f t)
 rw [B]; have n : Mb fun q : R × R => if ofReal q.2 < dR m f q.1 then (1 : R8) else 0 :=
  Measurable.ite (mV (j5.comp m2) ((ab m f).comp m1)) mK mK
 rw [q3 n.aemeasurable]; refine lG mG fun s _ => ?_
 set d := m {x : X | ofReal s < (‖f x‖₊ : R8)}; have z : (∫⁻ t in Ioo (0 : R) a,
  (if ofReal s < dR m f t then (1 : R8) else 0)) =
  ∫⁻ t in Ioo (0 : R) a, (if ofReal t < d then (1 : R8) else 0) :=
  lG mO fun t _ => by simp only [ai,d]
 rw [z]; rcases le_total (ofReal a) d with v | g
 · rw [min_eq_left v]
   have k : (∫⁻ t in Ioo (0 : R) a, (if ofReal t < d then (1 : R8) else 0)) =
    ∫⁻ t in Ioo (0 : R) a, 1 :=
    lG mO fun t ht => x5 ((oJ ha |>.mpr ht.2).trans_le v)
   rw [k,setLIntegral_one,vO,v1]
 · rw [min_eq_right g]
   have b : d ≠ ⊤ := nT oF g; have l : d.toReal ≤ a := by have := tM oF g; rwa [tO ha.le] at this
   have k : (∫⁻ t in Ioo (0 : R) a, (if ofReal t < d then (1 : R8) else 0)) =
    ∫⁻ t in Ioo (0 : R) d.toReal, 1 := by
    rw [← lI mO,← lI mO]; refine lC fun t => ?_; by_cases ht : 0 < t
    · by_cases c : t < d.toReal
      · have i : t < a := c.trans_le l
        have D : ofReal t < d := by rw [← oT b]; exact oJ (ht.trans c) |>.mpr c
        rw [iM (mem_Ioo.mpr ⟨ht,i⟩),iM (mem_Ioo.mpr ⟨ht,c⟩),x5 D]
      · have r : ¬ (ofReal t < d) := by
         rw [← oT b]; exact E4.mpr (oL (E4.mp c))
        by_cases i : t < a
        · rw [iM (mem_Ioo.mpr ⟨ht,i⟩),F7 (fun h => c h.2),x6 r]
        · rw [F7 (fun h => i h.2),F7 (fun h => c h.2)]
    · simp [ht]
   rw [k,setLIntegral_one,vO,v1,oT b]
private lemma ay {X K : Type*} [MS X] [RK K] (v : Measure X) [SFinite v] {f g : X → K}
 (hf : AEMeasurable f v) (hg : AEMeasurable g v)
 (h6 : ∀ s : R, 0 < s → v {x : X | ofReal s < (‖f x‖₊ : R8)} ≠ ⊤)
 (h7 : ∀ s : R, 0 < s → v {x : X | ofReal s < (‖g x‖₊ : R8)} ≠ ⊤)
 {a : R} (ha : 0 < a) :
 (∫⁻ t in Ioo (0 : R) a, dR v (f + g) t) ≤ (∫⁻ t in Ioo (0 : R) a, dR v f t) +
   (∫⁻ t in Ioo (0 : R) a, dR v g t) := by
 have j : uI univ = 1 := by simp [unitIntervalMeasure,Real.volume_Ioo]
 have : PM uI := ⟨j⟩; set f' := hf.mk f; set g' := hg.mk g; rw [ac (hf.ae_eq_mk.add hg.ae_eq_mk),
  ac hf.ae_eq_mk,
  ac hg.ae_eq_mk]
 set h' := f' + g'; have J : Mb f' := hf.measurable_mk
 have hI : Mb g' := hg.measurable_mk; have L : Mb h' := J.add hI
 have hO : ∀ s : R, 0 < s → v {x : X | ofReal s < (‖h' x‖₊ : R8)} ≠ ⊤ := by
  intro s hs; have D : {x : X | ofReal s < (‖h' x‖₊ : R8)} ⊆
   {x : X | ofReal (s / 2) < (‖f' x‖₊ : R8)} ∪ {x : X | ofReal (s / 2) < (‖g' x‖₊ : R8)} := by
   intro x hx; simp only [pM,← oC,x0,oK hs.le,oK (v6 hs).le] at hx ⊢
   have kr : ‖h' x‖ ≤ ‖f' x‖ + ‖g' x‖ := nA (f' x) (g' x)
   rcases lt_or_ge (s / 2) ‖f' x‖ with h1 | h1
   · exact Or.inl h1
   · refine Or.inr ?_; change s / 2 < ‖g' x‖; linarith
  have ke : v {x : X | ofReal (s / 2) < (‖f' x‖₊ : R8)} =
   v {x : X | ofReal (s / 2) < (‖f x‖₊ : R8)} :=
   q5 (hf.ae_eq_mk.symm.mono fun x hx => propext ⟨fun h => by
     have h' : ofReal (s / 2) < (‖hf.mk f x‖₊ : R8) := pM.mp h; rw [hx] at h'; exact pM.mpr h',
     fun h => by
      have h' : ofReal (s / 2) < (‖f x‖₊ : R8) := pM.mp h; rw [← hx] at h'; exact pM.mpr h'⟩)
  have k9 : v {x : X | ofReal (s / 2) < (‖g' x‖₊ : R8)} =
   v {x : X | ofReal (s / 2) < (‖g x‖₊ : R8)} :=
   q5 (hg.ae_eq_mk.symm.mono fun x hx => propext ⟨fun h => by
     have h' : ofReal (s / 2) < (‖hg.mk g x‖₊ : R8) := pM.mp h; rw [hx] at h'; exact pM.mpr h',
     fun h => by
      have h' : ofReal (s / 2) < (‖g x‖₊ : R8) := pM.mp h; rw [← hx] at h'; exact pM.mpr h'⟩)
  refine nT ?_ ((mM D).trans (measure_union_le _ _))
  rw [ke,k9]; exact j2.mpr ⟨h6 _ (v6 hs),h7 _ (v6 hs)⟩
 set ν : Measure (X × R) := v.prod uI; have z : ∀ u : X → K, Mb u →
  dR ν (fun q => u q.1) = dR v u := by
  intro u kH; funext t; simp only [decreasingRearrangement]; congr 1; ext s
  have kf : ν {q : X × R | s < (‖u q.1‖₊ : R8)} = v {x : X | s < (‖u x‖₊ : R8)} := by
   rw [show ({q : X × R | s < (‖u q.1‖₊ : R8)} : Set (X × R)) =
    {x : X | s < (‖u x‖₊ : R8)} ×ˢ (univ : Set R) by ext q; simp,
    Measure.prod_prod, j, u2]
  simp only [pM,kf]
 set r : R8 := dR v h' a; by_cases c : r = ⊤
 · have T : (∫⁻ t in Ioo (0 : R) a, dR v f' t) + (∫⁻ t in Ioo (0 : R) a, dR v g' t) = ⊤ := by
    rw [eq_top_iff]; refine le_of_forall_lt fun b hb => ?_; lift b to NNReal using hb.ne_top
    set s : R := 4 * ((b : R) + 1) / a; have y : 0 < s := by positivity
    have N : ofReal s < r := by simp [c]
    rw [ai] at N; have D : {x : X | ofReal s < (‖h' x‖₊ : R8)} ⊆
     {x : X | ofReal (s / 2) < (‖f' x‖₊ : R8)} ∪ {x : X | ofReal (s / 2) < (‖g' x‖₊ : R8)} := by
     intro x hx; simp only [pM,← oC,x0,oK y.le,oK (v6 y).le] at hx ⊢
     have kr : ‖h' x‖ ≤ ‖f' x‖ + ‖g' x‖ := nA (f' x) (g' x)
     rcases lt_or_ge (s / 2) ‖f' x‖ with h1 | h1
     · exact Or.inl h1
     · refine Or.inr ?_; change s / 2 < ‖g' x‖; linarith
    have U := N.trans_le ((mM D).trans (measure_union_le _ _)); have kd : ofReal (a / 2) < v
     {x : X | ofReal (s / 2) < (‖f' x‖₊ : R8)} ∨
     ofReal (a / 2) <
     v {x : X | ofReal (s / 2) < (‖g' x‖₊ : R8)} := by
     by_contra kl
     push Not at kl
     have kq : ofReal a = ofReal (a / 2) + ofReal (a / 2) := by
      rw [← oA (v6 ha).le (v6 ha).le,add_halves]
     exact not_le_of_gt U ((u9 kl.1 kl.2).trans_eq kq.symm)
    have hD : (b : R8) < ofReal (s / 2) * ofReal (a / 2) := by
     rw [← oM (v6 y).le,← oC]; apply (oK (NNReal.coe_nonneg b)).mpr
     have : s / 2 * (a / 2) = (b : R) + 1 := by simp only [s]; field_simp; ring
     linarith
    rcases kd with hO | kA
    · refine hD.trans_le (le_trans ?_ le_self_add)
      calc ofReal (s / 2) * ofReal (a / 2)
        = ∫⁻ t in Ioo (0 : R) (a / 2), ofReal (s / 2) := by
            rw [lK,vO,v1]
        _ ≤ ∫⁻ t in Ioo (0 : R) (a / 2), dR v f' t := q2 mO fun t ht =>
             ((ai v f' _).mpr ((oJ (v6 ha) |>.mpr ht.2).trans hO)).le
        _ ≤ ∫⁻ t in Ioo (0 : R) a, dR v f' t := q1 (A0 (half_lt_self ha).le)
    · refine hD.trans_le (le_trans ?_ le_add_self)
      calc ofReal (s / 2) * ofReal (a / 2)
        = ∫⁻ t in Ioo (0 : R) (a / 2), ofReal (s / 2) := by
            rw [lK,vO,v1]
        _ ≤ ∫⁻ t in Ioo (0 : R) (a / 2), dR v g' t := q2 mO fun t ht =>
             ((ai v g' _).mpr ((oJ (v6 ha) |>.mpr ht.2).trans kA)).le
        _ ≤ ∫⁻ t in Ioo (0 : R) a, dR v g' t := q1 (A0 (half_lt_self ha).le)
   rw [T]; exact le_top
 · set E₁ : Set X := {x : X | r < (‖h' x‖₊ : R8)}; set E₂ : Set X := {x : X | r = (‖h' x‖₊ : R8)}
   have W : MT E₁ := mV mK L.nnnorm.coe_nnreal_ennreal; have k8 : MT E₂ := measurableSet_eq_fun mK
    L.nnnorm.coe_nnreal_ennreal
   have w : Disjoint E₁ E₂ := dL.mpr fun x kD kb => kD.ne kb; have C : v E₁ ≤ ENNReal.ofReal a := by
    have hY : E₁ = ⋃ n : ℕ, {x : X | r + ((n : R8) + 1)⁻¹ < (‖h' x‖₊ : R8)} := by
     ext x; simp only [E₁,pM,uM]
     refine ⟨fun hx => ?_, fun ⟨n,hn⟩ => lX le_self_add hn⟩
     obtain ⟨m,k2,kB⟩ := exists_between hx
     obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt k2).ne'; refine ⟨n, lX (u8 ?_ _)
      ((add_tsub_cancel_of_le k2.le).symm ▸ kB)⟩
     exact (ENNReal.inv_le_inv.mpr le_self_add).trans hn.le
    have kc : Monotone fun n : ℕ =>
     {x : X | r + ((n : R8) + 1)⁻¹ < (‖h' x‖₊ : R8)} := fun m n ka x hx =>
     lX (u8 (ENNReal.inv_le_inv.mpr (add_le_add_left (Nat.cast_le.mpr ka) 1)) _) hx
    rw [hY,kc.measure_iUnion]; refine iSup_le fun n => E4.mp ?_
    rw [← ai]; have kp : (0 : R8) < ((n : R8) + 1)⁻¹ := ENNReal.inv_pos.mpr (by finiteness)
    exact E4.mpr (ENNReal.lt_add_right c kp.ne').le
   have G : (∫⁻ t in Ioo (0 : R) a, dR v h' t) =
    (∫⁻ x in E₁, (‖h' x‖₊ : R8) ∂v) + r * (ofReal a - v E₁) := by
    have kn : ∀ t ∈ Ioo (0 : R) a, r ≤ dR v h' t := fun t ht => aa v h' ht.2.le
    have A : (∫⁻ t in Ioo (0 : R) a, dR v h' t) = (∫⁻ t in Ioo (0 : R) a, (dR v h' t - r)) +
      r * ENNReal.ofReal a := by
     have i : (∫⁻ t in Ioo (0 : R) a, dR v h' t) = ∫⁻ t in Ioo (0 : R) a, ((dR v h' t - r) + r) :=
      lG mO fun t ht => (tsub_add_cancel_of_le (kn t ht)).symm
     rw [i,lintegral_add_right _ mK,lK,vO,v1]
    have Z : (∫⁻ x in E₁, (‖h' x‖₊ : R8) ∂v) =
     (∫⁻ x in E₁, ((‖h' x‖₊ : R8) - r) ∂v) + r * v E₁ := by
     have i : (∫⁻ x in E₁, (‖h' x‖₊ : R8) ∂v) = ∫⁻ x in E₁, (((‖h' x‖₊ : R8) - r) + r) ∂v := lG W
      fun x hx => (tsub_add_cancel_of_le (le_of_lt hx)).symm
     rw [i,lintegral_add_right _ mK,lK]
    have hG : (∫⁻ t in Ioo (0 : R) a, (dR v h' t - r)) = ∫⁻ x in E₁, ((‖h' x‖₊ : R8) - r) ∂v := by
     have k6 : ∀ u : R8, u = ∫⁻ s in Ioi (0 : R), (if ofReal s < u then (1 : R8) else 0) := fun u =>
      by simpa [one_div,inv_one,ENNReal.rpow_one] using (aq z1 u).symm
     have hl : (∫⁻ t in Ioo (0 : R) a, (dR v h' t - r)) = ∫⁻ s in Ioi (0 : R),
       v {x : X | r + ofReal s < (‖h' x‖₊ : R8)} := by
      have h1 : (∫⁻ t in Ioo (0 : R) a, (dR v h' t - r)) = ∫⁻ t in Ioo (0 : R) a, ∫⁻ s in Ioi
       (0 : R), if ofReal s < dR v h' t - r then 1 else 0 :=
       lC fun t => k6 _
      rw [h1]; have hm : Mb fun q : R × R => if ofReal q.2 < dR v h' q.1 - r then (1 : R8) else 0 :=
       Measurable.ite (mV (j5.comp m2) (((ab v h').sub mK).comp m1)) mK mK
      rw [q3 hm.aemeasurable]; refine lG mG fun s hs => ?_
      set ds := v {x : X | r + ofReal s < (‖h' x‖₊ : R8)}
      have ho : {x : X | r + ofReal s < (‖h' x‖₊ : R8)} ⊆ E₁ :=
       fun x hx => pM.mpr (lX le_self_add (pM.mp hx))
      have Q : ds ≤ ENNReal.ofReal a := (mM ho).trans C; have p : ds ≠ ⊤ := nT oF Q
      have kj : ds.toReal ≤ a := by have := tM oF Q; rwa [tO ha.le] at this
      have k5 : ∀ t : R, (ofReal s < dR v h' t - r ↔ ofReal t < ds) := fun t => by
       rw [lt_tsub_iff_left,ai]
      rw [← lI mO, ← oT p, show ofReal ds.toReal = ∫⁻ t in Ioo (0 : R) ds.toReal, (1 : R8) by
        rw [setLIntegral_one,vO,v1],
       ← lI mO]
      refine lC fun t => ?_
      by_cases ht : 0 < t
      · by_cases M : t < ds.toReal
        · have hW : t < a := M.trans_le kj
          have N : ofReal t < ds := by rw [← oT p]; exact oJ (ht.trans M) |>.mpr M
          rw [iM (mem_Ioo.mpr ⟨ht,hW⟩),iM (mem_Ioo.mpr ⟨ht,M⟩),x5 ((k5 t).mpr N)]
        · have ko : ¬ (ofReal t < ds) := by
           rw [← oT p]; exact E4.mpr (oL (E4.mp M))
          by_cases hW : t < a
          · rw [iM (mem_Ioo.mpr ⟨ht,hW⟩),F7 (fun h => M h.2),x6 (mt (k5 t).mp ko)]
          · rw [F7 (fun h => hW h.2),F7 (fun h => M h.2)]
      · simp [ht]
     have kC : (∫⁻ x in E₁, ((‖h' x‖₊ : R8) - r) ∂v) = ∫⁻ s in Ioi (0 : R),
       v {x : X | r + ofReal s < (‖h' x‖₊ : R8)} := by
      have h1 : (∫⁻ x in E₁, ((‖h' x‖₊ : R8) - r) ∂v) = ∫⁻ x in E₁, (∫⁻ s in Ioi (0 : R),
        if ofReal s < (‖h' x‖₊ : R8) - r then 1 else 0) ∂v :=
       lC fun x => k6 _
      rw [h1]; have hm : Mb fun q : X × R =>
       if ofReal q.2 < (‖h' q.1‖₊ : R8) - r then (1 : R8) else 0 :=
       Measurable.ite (mV (j5.comp m2) ((L.nnnorm.coe_nnreal_ennreal.sub mK).comp m1)) mK mK
      rw [q3 hm.aemeasurable]; refine lG mG fun s _ => ?_
      set Fs := {x : X | r + ofReal s < (‖h' x‖₊ : R8)}; have kt : MT Fs := mV mK
       L.nnnorm.coe_nnreal_ennreal
      have D : Fs ⊆ E₁ := fun x hx => pM.mpr (lX le_self_add (pM.mp hx))
      calc (∫⁻ x in E₁, (if ofReal s < (‖h' x‖₊ : R8) - r then (1 : R8) else 0) ∂v)
        = ∫⁻ x in E₁, Fs.indicator 1 x ∂v := lC fun x => by
            simp [Set.indicator_apply,Fs,lt_tsub_iff_left]
        _ = (v.restrict E₁) Fs := lintegral_indicator_one kt
        _ = v Fs := by rw [rS kt,A8 D]
     rw [hl,kC]
    have km : r * ofReal a = r * v E₁ + r * (ofReal a - v E₁) := by
     rw [← mul_add,add_tsub_cancel_of_le C]
    rw [A,hG,Z,km,add_assoc]
   have ki : r ≠ 0 → ofReal a ≤ v E₁ + v E₂ := by
    intro H; rw [← measure_union w k8]
    have k0 : 0 < r := pos_iff_ne_zero.mpr H; set r0 : NNReal := r.toNNReal
    have k3 : r = (r0 : R8) := (ENNReal.coe_toNNReal c).symm; have d : 0 < (r0 : R) := j4 H c
    have B : E₁ ∪ E₂ = ⋂ n : ℕ, {x : X | ofReal ((r0 : R) - (r0 : R) / ((n : R) + 2)) <
      (‖h' x‖₊ : R8)} := by
     ext x
     simp only [E₁,E₂,mem_union,pM,mem_iInter]; constructor
     · intro hx n
       have N : ofReal ((r0 : R) - (r0 : R) / ((n : R) + 2)) < (r0 : R8) := by
        rw [← oC]; refine oJ d |>.mpr ?_
        have : 0 < (r0 : R) / ((n : R) + 2) := v4 d (by positivity)
        linarith
       rcases hx with hx | hx
       · exact N.trans (k3 ▸ hx)
       · exact (k3.symm.trans hx) ▸ N
     · intro hx
       refine le_iff_lt_or_eq.mp ?_
       rw [k3,← oC,← oC,x0]; refine oL (D8 fun e hε => ?_)
       obtain ⟨n,hn⟩ := exists_nat_gt ((r0 : R) / e); have kE : (r0 : R) / ((n : R) + 2) < e := by
        rw [div_lt_iff₀ (by positivity)]
        have kF : (r0 : R) < (n : R) * e := (div_lt_iff₀ hε).mp hn; linarith
       have ks := hx n; rw [← oC,x0] at ks
       have kG : (r0 : R) - (r0 : R) / ((n : R) + 2) ≤ ‖h' x‖ := le_of_lt ((oK
         (I3.mpr (div_le_self d.le (by linarith)))).mp ks)
       linarith
    have kh : Antitone fun n : ℕ =>
     {x : X | ofReal ((r0 : R) - (r0 : R) / ((n : R) + 2)) < (‖h' x‖₊ : R8)} := by
     intro m n ka x hx; refine lX (oL ?_) hx
     exact sub_le_sub_left (div_le_div_of_nonneg_left d.le (by positivity)
      (by exact_mod_cast C7 ka 2)) _
    have kw : ∀ n : ℕ, ofReal a <
     v {x : X | ofReal ((r0 : R) - (r0 : R) / ((n : R) + 2)) < (‖h' x‖₊ : R8)} := by
     intro n; rw [← ai]; rw [show dR v h' a = (r0 : R8) from k3,← oC]
     exact oJ d |>.mpr (sub_lt_self _ (by positivity))
    have kg : v {x : X | ofReal ((r0 : R) - (r0 : R) / (((0 : ℕ) : R) + 2)) < (‖h' x‖₊ : R8)} ≠ ⊤ :=
     hO _ (sub_pos.mpr (div_lt_self d (by norm_num)))
    rw [B,kh.measure_iInter (fun n => (mV mK L.nnnorm.coe_nnreal_ennreal).nullMeasurableSet) ⟨0,kg⟩]
    exact le_iInf fun n => (kw n).le
   by_cases H : r = 0
   · rw [G,H,zero_mul,u0]
     set E : Set (X × R) := E₁ ×ˢ univ; have hh : MT E := W.prod MeasurableSet.univ
     have l : ν E ≤ ENNReal.ofReal a := by simpa [E,ν,Measure.prod_prod,j] using C
     have kx : (∫⁻ x in E₁, (‖h' x‖₊ : R8) ∂v) = ∫⁻ q in E, (‖h' q.1‖₊ : R8) ∂ν := by
      have h9 : ν.restrict E = (v.restrict E₁).prod uI := by
       dsimp [ν,E]; rw [← Measure.prod_restrict,Gt]
      rw [h9, lintegral_prod (fun q : X × R => (‖h' q.1‖₊ : R8))
       (L.nnnorm.coe_nnreal_ennreal.comp m1).aemeasurable]
      simp [j]
     rw [kx]
     calc (∫⁻ q in E, (‖h' q.1‖₊ : R8) ∂ν)
       ≤ ∫⁻ q in E, ((‖f' q.1‖₊ : R8) + (‖g' q.1‖₊ : R8)) ∂ν := lM fun q => by
            simp only [h',pA,← ENNReal.coe_add,ENNReal.coe_le_coe]; exact nnnorm_add_le _ _
       _ = (∫⁻ q in E, (‖f' q.1‖₊ : R8) ∂ν) + (∫⁻ q in E, (‖g' q.1‖₊ : R8) ∂ν) := lintegral_add_left
           (J.nnnorm.coe_nnreal_ennreal.comp m1) _
       _ ≤ (∫⁻ t in Ioo (0 : R) a, dR ν (fun q => f' q.1) t) +
           (∫⁻ t in Ioo (0 : R) a, dR ν (fun q => g' q.1) t) :=
           u9 (ax ν (J.comp m1).aemeasurable hh ha l) (ax ν (hI.comp m1).aemeasurable hh ha l)
       _ = _ := by rw [z f' J,z g' hI]
   · set rem : R8 := ofReal a - v E₁
     have V : rem ≠ ⊤ := nT oF tsub_le_self; have F : rem ≤ v E₂ := tsub_le_iff_left.mpr (ki H)
     have O : v E₂ ≠ ⊤ := by
      have k0 : 0 < r := pos_iff_ne_zero.mpr H; have k : 0 < r.toReal := j4 H c
      refine nT (hO (r.toReal / 2) (v6 k)) (mM ?_)
      intro x hx; have kv : r = (‖h' x‖₊ : R8) := pM.mp hx; rw [pM,← kv]; conv_rhs => rw [← oT c]
      exact (oJ k).mpr (half_lt_self k)
     obtain ⟨S,k4,Y,k7⟩ : ∃ S : Set (X × R), MT S ∧ S ⊆ E₂ ×ˢ univ ∧ ν S = rem := by
      by_cases h8 : v E₂ = 0
      · have kk : rem = 0 := nonpos_iff_eq_zero.mp (F.trans_eq h8)
        exact ⟨∅,MeasurableSet.empty,empty_subset _,by simp [kk]⟩
      · set o : R := rem.toReal / (v E₂).toReal
        have ku : o ≤ 1 := (v5 (j4 h8 O)).mpr (tM O F)
        refine ⟨E₂ ×ˢ Ioo (0 : R) o, k8.prod mO, prod_mono_right (sU _), ?_⟩
        have B : Ioo (0 : R) o ∩ Ioo (0 : R) 1 = Ioo (0 : R) o := A8 (A0 ku)
        rw [Measure.prod_prod, uI, unitIntervalMeasure, rS mO, B, vO, v1, ← oT O, ← oM tN,
         H6 _ (j4 h8 O).ne',
         oT V]
     set E : Set (X × R) := (E₁ ×ˢ univ) ∪ S; have hh : MT E := (W.prod MeasurableSet.univ).union k4
     have P : Disjoint (E₁ ×ˢ (univ : Set R)) S := dL.mpr fun q ky kz => dL.mp w ky.1 (Y kz).1
     have l : ν E ≤ ENNReal.ofReal a := by
      rw [measure_union P k4,Measure.prod_prod,j,u2,k7]; exact (add_tsub_cancel_of_le C).le
     have k1 : (∫⁻ x in E₁, (‖h' x‖₊ : R8) ∂v) + r * rem = ∫⁻ q in E, (‖h' q.1‖₊ : R8) ∂ν := by
      rw [lintegral_union k4 P]; congr 1
      · rw [show ν.restrict (E₁ ×ˢ univ) = (v.restrict E₁).prod uI by
         rw [← Measure.prod_restrict,Gt],
         lintegral_prod (fun q : X × R => (‖h' q.1‖₊ : R8))
          (L.nnnorm.coe_nnreal_ennreal.comp m1).aemeasurable]
        simp [j]
      · have i : (∫⁻ q in S, (‖h' q.1‖₊ : R8) ∂ν) = ∫⁻ _ in S, r ∂ν := lG k4
         fun q hq => (Y hq).1.symm
        rw [i,lK,k7]
     rw [G,k1]
     calc (∫⁻ q in E, (‖h' q.1‖₊ : R8) ∂ν)
       ≤ ∫⁻ q in E, ((‖f' q.1‖₊ : R8) + (‖g' q.1‖₊ : R8)) ∂ν := lM fun q => by
            simp only [h',pA,← ENNReal.coe_add,ENNReal.coe_le_coe]; exact nnnorm_add_le _ _
       _ = (∫⁻ q in E, (‖f' q.1‖₊ : R8) ∂ν) + (∫⁻ q in E, (‖g' q.1‖₊ : R8) ∂ν) := lintegral_add_left
           (J.nnnorm.coe_nnreal_ennreal.comp m1) _
       _ ≤ (∫⁻ t in Ioo (0 : R) a, dR ν (fun q => f' q.1) t) +
           (∫⁻ t in Ioo (0 : R) a, dR ν (fun q => g' q.1) t) :=
           u9 (ax ν (J.comp m1).aemeasurable hh ha l) (ax ν (hI.comp m1).aemeasurable hh ha l)
       _ = _ := by rw [z f' J,z g' hI]
private lemma az {X K : Type*} [MS X] [RK K] (v : Measure X) {p : R} (hp : 1 ≤ p) {f g : X → K}
 (hf : AEMeasurable f v) (hg : AEMeasurable g v) :
 eN v p 1 (f + g) ≤ eN v p 1 f + eN v p 1 g := by
 by_cases L : eN v p 1 f = ⊤
 · simp [L]
 by_cases J : eN v p 1 g = ⊤
 · simp [J]
 have b : 0 < p := z1.trans_le hp; have c : ∀ u : X → K, eN v p 1 u ≠ ⊤ →
  ∀ s : R, 0 < s → v {x : X | ofReal s < (‖u x‖₊ : R8)} ≠ ⊤ := by
  intro u hO s hs O; have T := au v b u hs
  rw [O,G5 (oD.mpr b),G4 (oP.mpr (u7 b hs)).ne',top_le_iff]
   at T
  exact hO T
 set V : ℕ → Set X := fun n => {x : X | ofReal ((n : R) + 1)⁻¹ < (‖hf.mk f x‖₊ : R8)} ∪
   {x : X | ofReal ((n : R) + 1)⁻¹ < (‖hg.mk g x‖₊ : R8)}
 have Y : ∀ n, MT (V n) := fun n => (mV mK hf.measurable_mk.nnnorm.coe_nnreal_ennreal).union
   (mV mK hg.measurable_mk.nnnorm.coe_nnreal_ennreal)
 have hY : ∀ n, v (V n) < ⊤ := fun n => by
  have hs : 0 < ((n : R) + 1)⁻¹ := by positivity
  refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr ?_,
   lt_top_iff_ne_top.mpr ?_⟩)
  · have w : v {x : X | ofReal ((n : R) + 1)⁻¹ < (‖hf.mk f x‖₊ : R8)} =
     v {x : X | ofReal ((n : R) + 1)⁻¹ < (‖f x‖₊ : R8)} :=
     q5 (hf.ae_eq_mk.symm.mono fun x hx => propext ⟨fun h => by
       have h' : ofReal ((n : R) + 1)⁻¹ < (‖hf.mk f x‖₊ : R8) := pM.mp h
       rw [hx] at h'; exact pM.mpr h',
       fun h => by
        have h' : ofReal ((n : R) + 1)⁻¹ < (‖f x‖₊ : R8) := pM.mp h
        rw [← hx] at h'; exact pM.mpr h'⟩)
    rw [w]; exact c f L _ hs
  · have w : v {x : X | ofReal ((n : R) + 1)⁻¹ < (‖hg.mk g x‖₊ : R8)} =
     v {x : X | ofReal ((n : R) + 1)⁻¹ < (‖g x‖₊ : R8)} :=
     q5 (hg.ae_eq_mk.symm.mono fun x hx => propext ⟨fun h => by
       have h' : ofReal ((n : R) + 1)⁻¹ < (‖hg.mk g x‖₊ : R8) := pM.mp h
       rw [hx] at h'; exact pM.mpr h',
       fun h => by
        have h' : ofReal ((n : R) + 1)⁻¹ < (‖g x‖₊ : R8) := pM.mp h
        rw [← hx] at h'; exact pM.mpr h'⟩)
    rw [w]; exact c g J _ hs
 set U : Set X := ⋃ n, V n; have h8 : MT U := MeasurableSet.iUnion Y
 set μ0 : Measure X := v.restrict U; have : SigmaFinite μ0 :=
  ⟨⟨{ set := fun n => Uᶜ ∪ V n
      set_mem := fun _ => trivial
      finite := fun n => by
       rw [rS (h8.compl.union (Y n)),union_inter_distrib_right,compl_inter_self,empty_union]
       exact (mM inter_subset_left).trans_lt (hY n)
      spanning := by
       ext x; simp only [uM,mem_union,mem_compl_iff,mem_univ,iff_true]
       by_cases hx : x ∈ U
       · obtain ⟨i,hi⟩ := uM.mp hx; exact ⟨i,Or.inr hi⟩
       · exact ⟨0,Or.inl hx⟩ }⟩⟩
 have D : ∀ u : X → K, (∀ᵐ x ∂v, x ∉ U → u x = 0) → dR μ0 u = dR v u := by
  intro u hu; funext t; simp only [decreasingRearrangement]; congr 1; ext s
  have Z : μ0 {x : X | s < (‖u x‖₊ : R8)} = v {x : X | s < (‖u x‖₊ : R8)} := by
   rw [Measure.restrict_apply₀' h8.nullMeasurableSet]; refine q5 (hu.mono fun x hx => propext ?_)
   change (x ∈ {y : X | s < (‖u y‖₊ : R8)} ∩ U) ↔ (x ∈ {y : X | s < (‖u y‖₊ : R8)})
   refine ⟨fun h => h.1, fun h => ⟨h,by_contra fun e => ?_⟩⟩
   have h' : s < (‖u x‖₊ : R8) := pM.mp h; simp [hx e] at h'
  simp only [pM,Z]
 have h7 : ∀ᵐ x ∂v, x ∉ U → f x = 0 := by
  filter_upwards [hf.ae_eq_mk] with x hx e
  rw [hx]; by_contra j; obtain ⟨n,hn⟩ := q8 (E5.mpr j); refine e (uM.mpr ⟨n,Or.inl (pM.mpr ?_)⟩)
  rw [← oC,x0]; exact (oJ (E5.mpr j)).mpr (by simpa [one_div] using hn)
 have h6 : ∀ᵐ x ∂v, x ∉ U → g x = 0 := by
  filter_upwards [hg.ae_eq_mk] with x hx e
  rw [hx]; by_contra j; obtain ⟨n,hn⟩ := q8 (E5.mpr j); refine e (uM.mpr ⟨n,Or.inr (pM.mpr ?_)⟩)
  rw [← oC,x0]; exact (oJ (E5.mpr j)).mpr (by simpa [one_div] using hn)
 have P : ∀ᵐ x ∂v, x ∉ U → (f + g) x = 0 := by
  filter_upwards [h7, h6] with x ho hG e; simp [ho e,hG e]
 have d : ∀ u : X → K, (∀ᵐ x ∂v, x ∉ U → u x = 0) → eN μ0 p 1 u = eN v p 1 u := fun u hu => by
  simp only [aj,D u hu]
 rw [← d (f + g) P,← d f h7,← d g h6]
 have G : ∀ s : R, 0 < s → μ0 {x : X | ofReal s < (‖f x‖₊ : R8)} ≠ ⊤ :=
  fun s hs => nT (c f L s hs) (Measure.restrict_le_self (s := U) _)
 have H : ∀ s : R, 0 < s → μ0 {x : X | ofReal s < (‖g x‖₊ : R8)} ≠ ⊤ :=
  fun s hs => nT (c g J s hs) (Measure.restrict_le_self (s := U) _)
 rcases C5 hp with rfl | F
 · have z : ∀ u : X → K, eN μ0 1 1 u = ⨆ n : ℕ, ∫⁻ t in Ioo (0 : R) ((n : R) + 1), dR μ0 u t := by
    intro u; rw [aj]; have N : (∫⁻ t in Ioi (0 : R), ofReal (t ^ ((1 : R) / 1 - 1)) * dR μ0 u t) =
     ∫⁻ t in Ioi (0 : R), dR μ0 u t :=
     lG mG fun t _ => by simp
    rw [N]; have E : Ioi (0 : R) = ⋃ n : ℕ, Ioo (0 : R) ((n : R) + 1) := by
     ext t; simp only [mem_Ioi,uM,mem_Ioo]
     exact ⟨fun ht => ⟨⌊t⌋₊,ht,Nat.lt_floor_add_one t⟩, fun ⟨_,ht,_⟩ => ht⟩
    have M : Monotone fun n : ℕ => Ioo (0 : R) ((n : R) + 1) := fun m n h9 =>
     A0 (by exact_mod_cast C7 h9 1)
    rw [E,setLIntegral_iUnion_of_directed _ M.directed_le]
   rw [z (f + g)]; refine iSup_le fun n => ?_
   refine (ay μ0 hf.restrict hg.restrict G H (by positivity)).trans ?_
   exact u9 (by rw [z f]; exact le_iSup (fun k : ℕ =>
                ∫⁻ t in Ioo (0 : R) ((k : R) + 1), dR μ0 f t) n)
                (by rw [z g]; exact le_iSup (fun k : ℕ =>
                    ∫⁻ t in Ioo (0 : R) ((k : R) + 1), dR μ0 g t) n)
 · have hβ : 0 < 1 - 1 / p := sub_pos.mpr (div_lt_one b |>.mpr F); have hI : ∀ t : R, 0 < t → ofReal
    (t ^ (1 / p - 1)) = ofReal (1 - 1 / p) * ∫⁻ a in Ioi t, ofReal (a ^ (1 / p - 2)) := by
    intro t ht; have Q : 1 / p - 2 < -1 := by linarith
    have B : IntegrableOn (fun a : R => a ^ (1 / p - 2)) (Ioi t) volume :=
     integrableOn_Ioi_rpow_of_lt Q ht
    have hW : ∀ᵐ a ∂(volume.restrict (Ioi t)), 0 ≤ a ^ (1 / p - 2) := (aR mG).mono
     fun a ha => rP (ht.trans ha).le _
    rw [← lO B hW,integral_Ioi_rpow_of_lt Q ht,← oM hβ.le]
    congr 1; have j : 1 / p - 1 ≠ 0 := by linarith
    have A : (1 / p - 2 : R) + 1 = 1 / p - 1 := by ring
    have hD : p ≠ 0 := b.ne'; have S : 1 - p ≠ 0 := sub_ne_zero.mpr F.ne
    rw [A]; field_simp [hD, S, j]; ring
   have r : ∀ u : X → K, eN μ0 p 1 u = ofReal (1 - 1 / p) * ∫⁻ a in Ioi (0 : R), ofReal
     (a ^ (1 / p - 2)) * (∫⁻ t in Ioo (0 : R) a, dR μ0 u t) := by
    intro u; rw [aj]; have h1 : (∫⁻ t in Ioi (0 : R), ofReal (t ^ (1 / p - 1)) * dR μ0 u t) = ofReal
     (1 - 1 / p) * ∫⁻ t in Ioi (0 : R), ∫⁻ a in Ioi (0 : R),
       if t < a then ofReal (a ^ (1 / p - 2)) * dR μ0 u t
       else 0 := by
     rw [← q4 _ _ oF]; refine lG mG fun t ht => ?_; have l : 0 < t := ht; rw [hI t l,u4]
     congr 1; have W : (∫⁻ a in Ioi t, ofReal (a ^ (1 / p - 2))) * dR μ0 u t =
      ∫⁻ a in Ioi t, ofReal (a ^ (1 / p - 2)) * dR μ0 u t := by
      exact (lintegral_mul_const'' _ (j5.comp (E7.pow_const _)).aemeasurable).symm
     rw [W,← lI mG,← lI mG]; refine lC fun a => ?_; by_cases C : t < a
     · simp [C,l.trans C]
     · by_cases hh : 0 < a <;> simp [C,hh]
    rw [h1]; congr 1; have hm : Mb fun q : R × R => if q.1 < q.2 then ofReal (q.2 ^ (1 / p - 2)) *
      dR μ0 u q.1 else 0 :=
     Measurable.ite (mV m1 m2) ((j5.comp (m2.pow_const _)).mul ((ab μ0 u).comp m1)) mK
    rw [q3 hm.aemeasurable]; refine lG mG fun a ha => ?_
    have h2 : (∫⁻ t in Ioi (0 : R), if t < a then ofReal (a ^ (1 / p - 2)) * dR μ0 u t else 0) =
     ∫⁻ t in Ioo (0 : R) a, ofReal (a ^ (1 / p - 2)) * dR μ0 u t := by
     rw [← lI mG,← lI mO]; refine lC fun t => ?_
     by_cases ht : 0 < t <;> by_cases C : t < a <;> simp [ht,C]
    rw [h2,q4 _ _ oF]
   rw [r (f + g),r f,r g,← mul_add]; refine F5 ?_ _
   have A : (∫⁻ a in Ioi (0 : R), ofReal (a ^ (1 / p - 2)) * (∫⁻ t in Ioo (0 : R) a, dR μ0 f t)) +
    (∫⁻ a in Ioi (0 : R), ofReal (a ^ (1 / p - 2)) * (∫⁻ t in Ioo (0 : R) a, dR μ0 g t)) =
    ∫⁻ a in Ioi (0 : R), ofReal (a ^ (1 / p - 2)) * ((∫⁻ t in Ioo (0 : R) a, dR μ0 f t) +
      (∫⁻ t in Ioo (0 : R) a, dR μ0 g t)) := by
    have o : ∀ u : X → K, Mb fun a : R => ofReal (a ^ (1 / p - 2)) *
      ∫⁻ t in Ioo (0 : R) a, dR μ0 u t := fun u =>
     (j5.comp (E7.pow_const _)).mul (Monotone.measurable fun a₁ a₂ ha => q1 (A0 ha))
    rw [← lintegral_add_left (o f)]; exact lC fun a => (mul_add _ _ _).symm
   rw [A]; exact q2 mG fun a ha => F5 (ay μ0 hf.restrict hg.restrict G H ha) _
private def LS {X : Type*} [MS X] (K : Type*) [RK K] (u : Measure X) (p : R) : Type _ :=
 {f : X →ₘ[u] K // eN u p 1 f < ⊤}
namespace LS
variable {α : Type*} [MeasurableSpace α] {𝕜 : Type*} [RCLike 𝕜] {μ : Measure α} {p : ℝ}
private lemma ext {f g : LS 𝕜 μ p} (h : f.1 = g.1) : f = g := Subtype.ext h
section Normed
variable [hp : Fact (1 ≤ p)]
private lemma one_le_p : 1 ≤ p := hp.out
private lemma p_pos : 0 < p := z1.trans_le hp.out
private noncomputable instance : Zero (LS 𝕜 μ p) := ⟨⟨0, by
  rw [ak p 1 (D4),am]; exact ENNReal.zero_lt_top⟩⟩
private noncomputable instance : Neg (LS 𝕜 μ p) := ⟨fun f => ⟨-f.1, by
  rw [ak p 1 (AEEqFun.coeFn_neg f.1),an]; exact f.2⟩⟩
private noncomputable instance : Add (LS 𝕜 μ p) := ⟨fun f g => ⟨f.1 + g.1, by
  refine lX ?_ (ENNReal.add_lt_top.mpr ⟨f.2,g.2⟩)
  rw [ak p 1 (aB f.1 g.1)]; exact az μ hp.out f.1.aemeasurable g.1.aemeasurable⟩⟩
private noncomputable instance : Sub (LS 𝕜 μ p) := ⟨fun f g => f + (-g)⟩
private noncomputable instance : SMul 𝕜 (LS 𝕜 μ p) := ⟨fun c f => ⟨c • f.1, by
  rw [ak p 1 (aS c f.1),ap]; exact eL G2 f.2⟩⟩
private noncomputable instance : AddCommGroup (LS 𝕜 μ p) where
 add_assoc a b c := ext (add_assoc a.1 b.1 c.1)
 zero_add a := ext (zero_add a.1)
 add_zero a := ext (u0 a.1)
 neg_add_cancel a := ext (neg_add_cancel a.1)
 add_comm a b := ext (add_comm a.1 b.1)
 sub_eq_add_neg _ _ := rfl
 nsmul := nsmulRec
 zsmul := zsmulRec
private noncomputable instance : NG (LS 𝕜 μ p) := AddGroupNorm.toNormedAddCommGroup
  { toFun := fun f => (eN μ p 1 f.1).toReal
    map_zero' := by
     change (eN μ p 1 (0 : α →ₘ[μ] 𝕜)).toReal = 0; rw [ak p 1 D4,am,Gb]
    eq_zero_of_map_eq_zero' := fun f a => by
     rw [ENNReal.toReal_eq_zero_iff,or_iff_left f.2.ne,av μ (z1.trans_le hp.out)] at a
     exact ext (AEEqFun.ext (a.trans D4.symm))
    add_le' := fun f g => by
     rw [← tA f.2.ne g.2.ne]; refine tM (j2.mpr ⟨f.2.ne,g.2.ne⟩) ?_
     rw [show (f + g).1 = f.1 + g.1 from rfl,ak p 1 (aB f.1 g.1)]
     exact az μ hp.out f.1.aemeasurable g.1.aemeasurable
    neg' := fun f => by
     simp only [show (-f).1 = -f.1 from rfl,ak p 1 (AEEqFun.coeFn_neg f.1),an] }
private lemma nd (f : LS 𝕜 μ p) : ‖f‖ = (eN μ p 1 f.1).toReal := rfl
private lemma on (f : LS 𝕜 μ p) : ofReal ‖f‖ = eN μ p 1 f.1 := oT f.2.ne
omit hp in
private lemma val_smul (c : 𝕜) (f : LS 𝕜 μ p) : (c • f).1 = c • f.1 := rfl
private noncomputable instance : NS 𝕜 (LS 𝕜 μ p) where
 one_smul f := ext (one_smul 𝕜 f.1)
 mul_smul a b f := ext (mul_smul a b f.1)
 smul_zero a := ext (@smul_zero 𝕜 (α →ₘ[μ] 𝕜) _ _ a)
 smul_add a f g := ext (smul_add a f.1 g.1)
 add_smul a b f := ext (add_smul a b f.1)
 zero_smul f := ext (zero_smul 𝕜 f.1)
 norm_smul_le c f := by
  refine v0 ?_
  rw [nd,nd,show (c • f).1 = c • f.1 from rfl,ak p 1 (aS c f.1),ap,tU,ENNReal.coe_toReal,x0]
private instance : CS (LS 𝕜 μ p) := by
 suffices B : ∀ u : ℕ → LS 𝕜 μ p, Sm (fun n => ‖u n‖) → HasSum u (Classical.choose (⟨0,trivial⟩ :
   ∃ _ : LS 𝕜 μ p, True)) ∨ ∃ s, HasSum u s by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : R) ^ n)
   (fun _ => by positivity) fun v hv => ?_
  set u : ℕ → LS 𝕜 μ p := fun n => v (n + 1) - v n; have hu : Sm fun n => ‖u n‖ :=
   Summable.of_nonneg_of_le (fun _ => nN _)
    (fun n => by rw [← dist_eq_norm']; exact (hv n n (n + 1) v9 (Ge n)).le)
    (summable_geometric_of_lt_one (by positivity) (by norm_num))
  obtain ⟨s,hs⟩ : ∃ s, HasSum u s := (B u hu).elim (fun h => ⟨_,h⟩) id; refine ⟨v 0 + s,?_⟩
  have hO : ∀ N : ℕ, v 0 + ∑ n ∈ Finset.range N, u n = v N := by
   intro N; induction N with
   | zero => simp
   | succ k ih => rw [sR,← add_assoc,ih]; dsimp [u]; abel
  simpa only [hO] using hs.tendsto_sum_nat.const_add (v 0)
 intro u hu; right; have a : 0 < p := z1.trans_le hp.out
 obtain ⟨M,hM⟩ : ∃ M : R8, M ≠ ⊤ ∧ (∑' n : ℕ, eN μ p 1 (u n).1) = M := by
  refine ⟨_,?_,rfl⟩
  have l : (∑' n : ℕ, eN μ p 1 (u n).1) = ofReal (∑' n : ℕ, ‖u n‖) := by
   rw [j1 (fun n => nN _) hu]; exact tsum_congr fun n => (on (u n)).symm
  rw [l]; exact oF
 set S : ℕ → α → R8 := fun N x => ∑ n ∈ Finset.range N, (‖(u n).1 x‖₊ : R8)
 have L : ∀ N, AEMeasurable (S N) μ := fun N => B4 _
  fun n _ => (u n).1.aemeasurable.nnnorm.coe_nnreal_ennreal
 have T : ∀ N : ℕ, eN μ p 1 (fun x => (S N x).toReal) ≤ M := by
  intro N; have V : ∀ K : ℕ,
   eN μ p 1 (fun x => (S K x).toReal) ≤ ∑ n ∈ Finset.range K, eN μ p 1 (u n).1 := by
   intro K; induction K with
   | zero =>
    simp only [S,Finset.range_zero,sY,Gb]; exact (am (K := R) μ p).le
   | succ k ih =>
    have hI : (fun x => (S (k + 1) x).toReal) =
     (fun x => (S k x).toReal) + (fun x => ‖(u k).1 x‖) := by
     funext x
     have k4 : S k x ≠ ⊤ := (G6.mpr fun n _ => G2).ne
     simp [S,Finset.sum_range_succ,ENNReal.toReal_add k4 ENNReal.coe_ne_top,coe_nnnorm]
    rw [hI,sR]; refine (az μ hp.out (L k).ennreal_toReal (u k).1.aemeasurable.norm).trans (u9 ih ?_)
    simp [aj,af]
  exact (V N).trans (hM.2 ▸ ENNReal.sum_le_tsum (Finset.range N))
 have b : μ {x : α | (∑' n : ℕ, (‖(u n).1 x‖₊ : R8)) = ⊤} = 0 := by
  set A := {x : α | (∑' n : ℕ, (‖(u n).1 x‖₊ : R8)) = ⊤}
  have w : ∀ K : ℕ, A ⊆ ⋃ N : ℕ, {x : α | ofReal ((K : R) + 1) < S N x} := by
   intro K x hx; have k3 : (⨆ N, S N x) = ⊤ := by rw [← ENNReal.tsum_eq_iSup_nat]; exact pM.mp hx
   have E : ofReal ((K : R) + 1) < ⨆ N, S N x := by simp [k3]
   simpa [Set.mem_iUnion,lt_iSup_iff] using E
  have q : ∀ K : ℕ, ofReal (p * ((K : R) + 1)) * μ A ^ (1 / p) ≤ M := by
   intro K; have z : Monotone fun N => {x : α | ofReal ((K : R) + 1) < S N x} :=
    fun m n y x hx => pM.mpr (lY (pM.mp hx) (Finset.sum_le_sum_of_subset (Finset.range_mono y)))
   have P : μ A ≤ ⨆ N, μ {x : α | ofReal ((K : R) + 1) < S N x} := (mM (w K)).trans_eq
    (z.measure_iUnion)
   have ho : μ A ^ (1 / p) ≤ ⨆ N, μ {x : α | ofReal ((K : R) + 1) < S N x} ^ (1 / p) := by
    refine (eR P (oD.mpr a).le).trans ?_
    refine v0 (B1 (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
      (tendsto_atTop_iSup fun m n y => mM (z y)))
     (tendsto_atTop_iSup fun m n y => eR (mM (z y)) (oD.mpr a).le))
   refine (F5 ho _).trans ?_
   rw [ENNReal.mul_iSup]; refine iSup_le fun N => ?_
   have hW : {x : α | ofReal ((K : R) + 1) < S N x} =
    {x : α | ofReal ((K : R) + 1) < (‖(S N x).toReal‖₊ : R8)} := by
    ext x
    have k2 : S N x ≠ ⊤ := (G6.mpr fun n _ => G2).ne
    simp only [pM,← oC,x0,rN tN,oT k2]
   rw [hW]; exact (au μ a _ (by positivity)).trans (T N)
  by_contra k1
  have hY : 0 < μ A ^ (1 / p) := ENNReal.rpow_pos (pos_iff_ne_zero.mpr k1) (by
    intro i; have h0 := q 0; rw [i, G5 (oD.mpr a),
     G4 (oP.mpr (by positivity)).ne', top_le_iff] at h0
    exact hM.1 h0)
  have W : μ A ^ (1 / p) ≠ ⊤ := by
   intro i; have h0 := q 0; rw [i,G4 (oP.mpr (by positivity)).ne',top_le_iff] at h0
   exact hM.1 h0
  set c : R := (μ A ^ (1 / p)).toReal; have D : 0 < c := j4 hY.ne' W
  obtain ⟨K,hK⟩ := exists_nat_gt (M.toReal / (p * c)); have r := tM hM.1 (q K)
  rw [tU,tO (by positivity)] at r
  have ka : M.toReal < p * ((K : R) + 1) * c := by
   have kb : M.toReal < (K : R) * (p * c) := (div_lt_iff₀ (u7 a D)).mp hK; nlinarith [u7 a D]
  linarith
 have d : ∀ᵐ x ∂μ, Sm fun n : ℕ => (u n).1 x := by
  filter_upwards [(ae_iff.mpr (by simpa using b) :
   ∀ᵐ x ∂μ, (∑' n : ℕ, (‖(u n).1 x‖₊ : R8)) ≠ ⊤)] with x hx
  refine H0 ?_
  have E : (∑' n : ℕ, (‖(u n).1 x‖₊ : R8)) < ⊤ := lt_top_iff_ne_top.mpr hx
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp E.ne)
 set sFn : α → 𝕜 := fun x => ∑' n : ℕ, (u n).1 x; have C : AEMeasurable sFn μ :=
  aemeasurable_of_tendsto_metrizable_ae atTop (fun N => B4 _ fun n _ => (u n).1.aemeasurable)
   (d.mono fun x hx => hx.hasSum.tendsto_sum_nat)
 have o : ∀ N : ℕ, eN μ p 1 (sFn - fun x => ∑ n ∈ Finset.range N, (u n).1 x) ≤
   ofReal (∑' k : ℕ, ‖u (k + N)‖) := by
  intro N; set g : ℕ → α → R8 := fun K x => if (∑' n : ℕ, (‖(u n).1 x‖₊ : R8)) = ⊤ then 0
   else ∑ k ∈ Finset.range K, (‖(u (k + N)).1 x‖₊ : R8)
  have U : ∀ x, Monotone fun K => g K x := by
   intro x m n y; simp only [g]; split_ifs
   · exact v9
   · exact Finset.sum_le_sum_of_subset (Finset.range_mono y)
  have Z : ∀ x, (⨆ K, g K x) ≠ ⊤ := by
   intro x; by_cases hx : (∑' n : ℕ, (‖(u n).1 x‖₊ : R8)) = ⊤
   · simp [g,hx]
   · simp only [g,x6 hx,← ENNReal.tsum_eq_iSup_nat]
     refine nT hx ?_
     exact ENNReal.tsum_comp_le_tsum_of_injective (D3 N) _
  have hD : ∀ᵐ x ∂μ, ‖sFn x - ∑ n ∈ Finset.range N, (u n).1 x‖ ≤ ‖(⨆ K, g K x).toReal‖ := by
   filter_upwards [d, (ae_iff.mpr (by simpa using b) :
    ∀ᵐ x ∂μ, (∑' n : ℕ, (‖(u n).1 x‖₊ : R8)) ≠ ⊤)] with x hx Q
   have X : sFn x - ∑ n ∈ Finset.range N, (u n).1 x = ∑' k : ℕ, (u (k + N)).1 x :=
    (eq_sub_of_add_eq' (hx.sum_add_tsum_nat_add N)).symm
   rw [X,rN tN]; have hG : Sm fun k : ℕ => ‖(u (k + N)).1 x‖ := hx.norm.comp_injective (D3 N)
   refine (H8 hG).trans_eq ?_
   simp only [g,x6 Q,← ENNReal.tsum_eq_iSup_nat]; have h6 : (∑' k : ℕ, (‖(u (k + N)).1 x‖₊ : R8)) =
    ofReal (∑' k : ℕ, ‖(u (k + N)).1 x‖) := by
    rw [j1 (fun _ => nN _) hG]; exact tsum_congr fun k => by rw [← x0,oC]
   rw [h6,tO (tsum_nonneg fun _ => nN _)]
  refine (al p hD).trans ?_
  rw [aw μ a U Z]; refine iSup_le fun K => ?_
  have V : ∀ J : ℕ, eN μ p 1 (fun x => (g J x).toReal) ≤
    ∑ k ∈ Finset.range J, eN μ p 1 (u (k + N)).1 := by
   intro J; induction J with
   | zero =>
    simp only [g,Finset.range_zero,sY,ite_self,Gb]; exact (am (K := R) μ p).le
   | succ j ih =>
    have O : ∀ᵐ x ∂μ, ‖(g (j + 1) x).toReal‖ ≤ ‖(g j x).toReal + ‖(u (j + N)).1 x‖‖ := by
     filter_upwards [(ae_iff.mpr (by simpa using b) :
    ∀ᵐ x ∂μ, (∑' n : ℕ, (‖(u n).1 x‖₊ : R8)) ≠ ⊤)] with x Q
     have k7 : (∑ k ∈ Finset.range j, (‖(u (k + N)).1 x‖₊ : R8)) ≠ ⊤ :=
      (G6.mpr fun _ _ => G2).ne
     simp [g, if_neg Q, Finset.sum_range_succ, ENNReal.toReal_add k7 G1, coe_nnnorm,
      abs_of_nonneg, add_nonneg, ENNReal.toReal_nonneg, norm_nonneg]
    have k9 : AEMeasurable (fun x => (g j x).toReal) μ := by
     have Y : (fun x => (g j x).toReal) =ᵐ[μ]
      fun x => (∑ k ∈ Finset.range j, (‖(u (k + N)).1 x‖₊ : R8)).toReal := by
      filter_upwards [(ae_iff.mpr (by simpa using b) :
    ∀ᵐ x ∂μ, (∑' n : ℕ, (‖(u n).1 x‖₊ : R8)) ≠ ⊤)] with x Q; simp [g,if_neg Q]
     exact (B4 _ fun k _ =>
      (u (k + N)).1.aemeasurable.nnnorm.coe_nnreal_ennreal).ennreal_toReal.congr Y.symm
    rw [sR]; refine (al p O).trans ?_; refine (az μ hp.out k9 (u (j + N)).1.aemeasurable.norm).trans
     (u9 ih ?_)
    simp [aj,af]
  refine (V K).trans ?_
  have h9 : (∑' k : ℕ, eN μ p 1 (u (k + N)).1) = ofReal (∑' k : ℕ, ‖u (k + N)‖) := by
   rw [j1 (fun _ => nN _) (hu.comp_injective (D3 N))]
   exact tsum_congr fun k => (on (u (k + N))).symm
  exact h9 ▸ ENNReal.sum_le_tsum (Finset.range K)
 have H : eN μ p 1 sFn < ⊤ := by
  have h0 := o 0; have h8 : (sFn - fun x : α => ∑ n ∈ Finset.range 0, (u n).1 x) = sFn := by
   funext x; simp
  rw [h8] at h0; exact lX h0 G0
 have f : AM sFn μ := C.aestronglyMeasurable; set s : LS 𝕜 μ p := ⟨AEEqFun.mk sFn f, by
   rw [ak p 1 (aK sFn f)]; exact H⟩
 refine ⟨s,?_⟩
 rw [hasSum_iff_tendsto_nat_of_summable_norm hu,tP]; intro e hε
 have t : Tendsto (fun N : ℕ => ∑' k : ℕ, ‖u (k + N)‖) atTop (𝓝 0) := tendsto_sum_nat_add
  (fun n => ‖u n‖)
 obtain ⟨N0,hh⟩ := (tP.mp t) e hε; refine ⟨N0,fun N hN => ?_⟩
 rw [y5,y4,nd]; have k0 : ((s - ∑ n ∈ Finset.range N, u n).1 : α → 𝕜) =ᵐ[μ]
  sFn - fun x => ∑ n ∈ Finset.range N, (u n).1 x := by
  have F : ∀ K : ℕ, ((∑ n ∈ Finset.range K, u n).1 : α → 𝕜) =ᵐ[μ]
   fun x => ∑ n ∈ Finset.range K, (u n).1 x := fun K => by
   induction K with
   | zero =>
    exact D4
   | succ k ih =>
    rw [sR]; filter_upwards [aB (∑ n ∈ Finset.range k, u n).1 (u k).1, ih] with x hx k5
    change (((∑ n ∈ Finset.range k, u n).1 + (u k).1 : α →ₘ[μ] 𝕜) : α → 𝕜) x = _; rw [hx,pA,k5,sR]
  filter_upwards [Gh s.1 (∑ n ∈ Finset.range N, u n).1, aK sFn f,
   F N] with x k8 h7 k6
  have G : (s - ∑ n ∈ Finset.range N, u n).1 = s.1 - (∑ n ∈ Finset.range N, u n).1 :=
   (v2 s.1 _).symm
  change ((s - ∑ n ∈ Finset.range N, u n).1 : α → 𝕜) x = _; rw [G]; rw [k8,Pi.sub_apply,h7,k6]; rfl
 rw [ak p 1 k0]; have r := tM oF (o N); rw [tO (tsum_nonneg fun _ => nN _)] at r; have E := hh N hN
 rw [j0,v1,aN (tsum_nonneg fun _ => nN _)] at E; exact r.trans_lt E
private noncomputable def toAEEqFun : LS 𝕜 μ p →ₗ[𝕜] (α →ₘ[μ] 𝕜) where
 toFun f := f.1
 map_add' _ _ := rfl
 map_smul' c f := val_smul c f
private lemma toAEEqFun_apply (f : LS 𝕜 μ p) : toAEEqFun f = f.1 := rfl
private lemma il : IL 𝕜 μ p 1 (LS 𝕜 μ p) := ⟨toAEEqFun, 1, 1, z1, z1, fun _ _ h => ext h,
  fun g => ⟨fun ⟨x,hx⟩ => by rw [← hx]; exact x.2, fun hg => ⟨(⟨g,hg⟩ : LS 𝕜 μ p), rfl⟩⟩,
  fun x => by rw [toAEEqFun_apply,u1,on]; exact ⟨v9,v9⟩⟩
end Normed
end LS

/-- Existence of a complete Lorentz space `L_{p,1}(μ; 𝕜)` for every `1 ≤ p < ∞`. -/
theorem exists_isLorentzSpace_one.{u} {α : Type u} [MeasurableSpace α] (𝕜 : Type u) [RCLike 𝕜]
 (μ : Measure α) {p : ℝ} (hp : 1 ≤ p) :
 ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E),
  CompleteSpace E ∧ IsLorentzSpace 𝕜 μ p 1 E := by
 have : Fact (1 ≤ p) := ⟨hp⟩; exact ⟨LS 𝕜 μ p, inferInstance, inferInstance, inferInstance, LS.il⟩
private noncomputable def aC {X : Type*} [MS X] (K : Type*) [RK K] (u : Measure X) (p : R)
 [Fact (1 ≤ p)] (E : Type*)
 [NG E] [NS K E]
 (hE : IL K u p 1 E) :
 E ≃L[K] LS K u p := by
 let T := hE.choose; let c := hE.choose_spec.choose
 let C := hE.choose_spec.choose_spec.choose; have d := hE.choose_spec.choose_spec.choose_spec
 rcases d with ⟨hc,hC,e,a,b⟩
 set eLin : E ≃ₗ[K] LS K u p := LinearEquiv.ofBijective
   ({ toFun := fun x => (⟨T x, (a (T x)).mp ⟨x,rfl⟩⟩ : LS K u p)
      map_add' := fun x y => LS.ext (T.map_add x y)
      map_smul' := fun r x => LS.ext (T.map_smul r x) } : E →ₗ[K] LS K u p)
   ⟨fun x y h => e (x8 Subtype.val h), fun g : LS K u p => ⟨((a g.1).mpr g.2).choose, LS.ext
     ((a g.1).mpr g.2).choose_spec⟩⟩
 refine
  { toLinearEquiv := eLin
    continuous_toFun := AddMonoidHomClass.continuous_of_bound eLin.toLinearMap C fun x => by
     rw [LS.nd]; have h := tM oF (b x).2; rwa [tO (gN hC.le (nN x))] at h
    continuous_invFun := AddMonoidHomClass.continuous_of_bound eLin.symm.toLinearMap c⁻¹ fun g => by
      set x := eLin.symm g; have hx : eLin x = g := eLin.apply_symm_apply g
      have h1 : c * ‖x‖ ≤ ‖g‖ := by
       rw [← hx,LS.nd]; have h := tM ((a (T x)).mp ⟨x,rfl⟩).ne (b x).1
       rwa [tO (gN hc.le (nN x))] at h
      rw [inv_mul_eq_div,le_div_iff₀' hc]; exact h1 }
section ProjectiveTensorConstruction
private noncomputable def aD (K : Type*) [RK K] {E F : Type*} [NG E] [NS K E]
 [NG F] [NS K F] (u : TP K E F) : R :=
 sInf {r : R | ∃ (n : ℕ) (x : Fin n → E) (y : Fin n → F), u = ∑ i, x i ⊗ₜ[K] y i ∧ r = ∑ i, ‖x i‖ *
  ‖y i‖}
private lemma aE (K : Type*) [RK K] {E F : Type*} [NG E] [NS K E] [NG F] [NS K F] (u : TP K E F) :
 {r : R | ∃ (n : ℕ) (x : Fin n → E) (y : Fin n → F),
  u = ∑ i, x i ⊗ₜ[K] y i ∧ r = ∑ i, ‖x i‖ * ‖y i‖}.Nonempty := by
 refine TensorProduct.induction_on u ?_ ?_ ?_
 · exact ⟨0,0,Fin.elim0,Fin.elim0,by simp,by simp⟩
 · intro x y
   exact ⟨‖x‖ * ‖y‖,1,fun _ => x,fun _ => y,by simp,by simp⟩
 · rintro u₁ u₂ ⟨r1,n1,x₁,y₁,rfl,rfl⟩ ⟨r2,n2,x₂,y₂,rfl,rfl⟩
   refine ⟨_,n1 + n2,Fin.append x₁ x₂,Fin.append y₁ y₂,?_,rfl⟩
   rw [Fin.sum_univ_add]; simp [Fin.append_left,Fin.append_right]
private lemma aF (K : Type*) [RK K] {E F : Type*} [NG E] [NS K E] [NG F] [NS K F] (u : TP K E F) :
 BddBelow {r : R | ∃ (n : ℕ) (x : Fin n → E) (y : Fin n → F),
  u = ∑ i, x i ⊗ₜ[K] y i ∧ r = ∑ i, ‖x i‖ * ‖y i‖} := by
 refine ⟨0,fun r hr => ?_⟩
 obtain ⟨n,x,y,_,rfl⟩ := pM.mp hr; exact sG fun i _ => gN (nN _) (nN _)
private lemma aG (K : Type*) [RK K] {E F : Type*} [NG E] [NS K E] [NG F] [NS K F] (u : TP K E F) :
 0 ≤ aD K u :=
 le_csInf (aE K u) fun _ hr => by
  obtain ⟨n,x,y,_,rfl⟩ := pM.mp hr; exact sG fun i _ => gN (nN _) (nN _)
private lemma aI (K : Type*) [RK K] {E F : Type*} [NG E] [NS K E] [NG F] [NS K F] {u : TP K E F}
 {n : ℕ} (x : Fin n → E) (y : Fin n → F) (hu : u = ∑ i, x i ⊗ₜ[K] y i) :
 aD K u ≤ ∑ i, ‖x i‖ * ‖y i‖ :=
 csInf_le (aF K u) (pM.mpr ⟨n,x,y,hu,rfl⟩)
private lemma aJ (K : Type*) [RK K] {E F : Type*} [NG E] [NS K E] [NG F] [NS K F] (x : E) (y : F) :
 aD K (x ⊗ₜ[K] y) ≤ ‖x‖ * ‖y‖ := by
 simpa using aI K (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) (by simp)
private lemma aL (K : Type*) [RK K] (E F : Type*) [NG E] [NS K E] [NG F] [NS K F] :
 aD K (0 : TP K E F) = 0 :=
 v8 (by simpa using aI K (Fin.elim0 : Fin 0 → E) Fin.elim0 (by simp))
  (aG K 0)
private lemma aO (K : Type*) [RK K] {E F : Type*} [NG E] [NS K E] [NG F] [NS K F] (u v : TP K E F) :
 aD K (u + v) ≤ aD K u + aD K v := by
 refine D8 fun e hε => ?_
 obtain ⟨r1,b,d⟩ := exists_lt_of_csInf_lt (aE K u)
  (A7 (aD K u) (v6 hε))
 obtain ⟨r2,a,f⟩ := exists_lt_of_csInf_lt (aE K v)
  (A7 (aD K v) (v6 hε))
 obtain ⟨n1,x₁,y₁,rfl,rfl⟩ := pM.mp b; obtain ⟨n2,x₂,y₂,rfl,rfl⟩ := pM.mp a
 have g : aD K ((∑ i, x₁ i ⊗ₜ[K] y₁ i) + ∑ i, x₂ i ⊗ₜ[K] y₂ i) ≤
  (∑ i, ‖x₁ i‖ * ‖y₁ i‖) + ∑ i, ‖x₂ i‖ * ‖y₂ i‖ := by
  have c := aI K (Fin.append x₁ x₂) (Fin.append y₁ y₂)
   (u := (∑ i, x₁ i ⊗ₜ[K] y₁ i) + ∑ i, x₂ i ⊗ₜ[K] y₂ i)
   (by rw [Fin.sum_univ_add]; simp [Fin.append_left,Fin.append_right])
  rwa [Fin.sum_univ_add, show (∑ i : Fin n1, ‖Fin.append x₁ x₂ (Fin.castAdd n2 i)‖ *
    ‖Fin.append y₁ y₂ (Fin.castAdd n2 i)‖) = ∑ i, ‖x₁ i‖ * ‖y₁ i‖ by
    simp [Fin.append_left],
   show (∑ i : Fin n2, ‖Fin.append x₁ x₂ (Fin.natAdd n1 i)‖ *
    ‖Fin.append y₁ y₂ (Fin.natAdd n1 i)‖) = ∑ i, ‖x₂ i‖ * ‖y₂ i‖ by
    simp [Fin.append_right]] at c
 linarith
private lemma aQ (K : Type*) [RK K] {E F : Type*} [NG E] [NS K E] [NG F] [NS K F] (c : K)
 (u : TP K E F) :
 aD K (c • u) ≤ ‖c‖ * aD K u := by
 by_cases hc : c = 0
 · subst hc; simp [aL]
 · have a : 0 < ‖c‖ := E5.mpr hc
   refine D8 fun e hε => ?_
   obtain ⟨r,hr,b⟩ := exists_lt_of_csInf_lt (aE K u)
    (A7 (aD K u) (v4 hε a))
   obtain ⟨n,x,y,rfl,rfl⟩ := pM.mp hr; have g := aI K (fun i => c • x i) y
    (u := c • ∑ i, x i ⊗ₜ[K] y i)
    (by rw [sD]; exact sC rfl fun i _ => (TensorProduct.smul_tmul' c (x i) (y i)).symm)
   have f : (∑ i, ‖c • x i‖ * ‖y i‖) = ‖c‖ * ∑ i, ‖x i‖ * ‖y i‖ := by
    rw [sM]; exact sC rfl fun i _ => by rw [y3,u4]
   have d : ‖c‖ * (∑ i, ‖x i‖ * ‖y i‖) < ‖c‖ * aD K (∑ i, x i ⊗ₜ[K] y i) + e := by
    calc ‖c‖ * (∑ i, ‖x i‖ * ‖y i‖)
      < ‖c‖ * (aD K (∑ i, x i ⊗ₜ[K] y i) + e / ‖c‖) := mul_lt_mul_of_pos_left b a
      _ = ‖c‖ * aD K (∑ i, x i ⊗ₜ[K] y i) + e := by
          rw [mul_add,H6 _ a.ne']
   linarith
private lemma aT (K : Type*) [RK K] {E F : Type*} [NG E] [NS K E] [NG F] [NS K F] (c : K)
 (u : TP K E F) :
 aD K (c • u) = ‖c‖ * aD K u := by
 by_cases hc : c = 0
 · subst hc; simp [aL]
 · refine v8 (aQ K c u) ?_
   have h := aQ K c⁻¹ (c • u); rw [inv_smul_smul₀ hc,norm_inv] at h
   exact (le_inv_mul_iff₀ (E5.mpr hc)).mp h
private lemma aU (K : Type*) [RK K] {E F : Type*} [NG E] [NS K E] [NG F] [NS K F] (u : TP K E F) :
 aD K (-u) = aD K u := by
 rw [← neg_one_smul K u,aT,norm_neg,norm_one,u1]
private lemma aV (K : Type*) [RK K] {E F G : Type*} [NG E] [NS K E] [NG F] [NS K F] [NG G] [NS K G]
 (B : E →L[K] F →L[K] G) (u : TP K E F) :
 ‖TensorProduct.lift B.toLinearMap₁₂ u‖ ≤ ‖B‖ * aD K u := by
 by_cases hB : ‖B‖ = 0
 · have h0 : TensorProduct.lift B.toLinearMap₁₂ u = 0 := TensorProduct.induction_on u (map_zero _)
     (fun x y => norm_le_zero_iff.mp <| by simpa [hB] using B.le_opNorm₂ x y)
     (fun _ _ h₁ h₂ => by rw [map_add,h₁,h₂,u0])
   rw [h0,hB,y2,zero_mul]
 · have a : 0 < ‖B‖ := lt_of_le_of_ne (nN B) (Ne.symm hB)
   rw [← div_le_iff₀' a]; refine le_csInf (aE K u) fun r hr => ?_
   obtain ⟨n,x,y,rfl,rfl⟩ := pM.mp hr; rw [div_le_iff₀' a,E1,sM]
   exact (nS _ _).trans (sL fun i _ => by simpa [mul_assoc] using B.le_opNorm₂ (x i) (y i))
private lemma aW (K : Type*) [RK K] {E F : Type*} [NG E] [NS K E] [NG F] [NS K F] (x : E) (y : F) :
 aD K (x ⊗ₜ[K] y) = ‖x‖ * ‖y‖ := by
 refine v8 (aJ K x y) ?_
 obtain ⟨f,d,a⟩ := exists_dual_vector'' K x; obtain ⟨g,e,b⟩ := exists_dual_vector'' K y
 set B : E →L[K] F →L[K] K := LinearMap.mkContinuous₂ (LinearMap.mk₂ K (fun u v => f u * g v)
   (fun u₁ u₂ v => by simp [add_mul]) (fun c u v => by simp [mul_assoc])
   (fun u v₁ v₂ => by simp [mul_add]) (fun c u v => by simp [mul_left_comm]))
  1 (fun u v => by
   dsimp; rw [u1,y1]
   calc ‖f u‖ * ‖g v‖ ≤ (‖f‖ * ‖u‖) * (‖g‖ * ‖v‖) :=
         mul_le_mul (f.le_opNorm u) (g.le_opNorm v) (nN _) (by positivity)
     _ ≤ (1 * ‖u‖) * (1 * ‖v‖) := mul_le_mul (gR d (nN _))
          (gR e (nN _)) (by positivity) (by positivity)
     _ = ‖u‖ * ‖v‖ := by ring)
 have i : ‖B‖ ≤ 1 := H2 _ z0 _
 have h : ‖TensorProduct.lift B.toLinearMap₁₂ (x ⊗ₜ[K] y)‖ = ‖x‖ * ‖y‖ := by
  change ‖f x * g y‖ = ‖x‖ * ‖y‖; rw [a,b,y1,rO,abs_norm,rO,abs_norm]
 calc ‖x‖ * ‖y‖ = ‖TensorProduct.lift B.toLinearMap₁₂ (x ⊗ₜ[K] y)‖ := h.symm
   _ ≤ ‖B‖ * aD K (x ⊗ₜ[K] y) := aV K B _
   _ ≤ 1 * aD K (x ⊗ₜ[K] y) := gR i (aG K _)
   _ = aD K (x ⊗ₜ[K] y) := u1 _
private lemma aX (K : Type*) [RK K] {E F : Type*} [NG E] [NS K E] [NG F] [NS K F] {u : TP K E F}
 (hu : aD K u = 0) : u = 0 := by
 classical
 by_contra M
 have l : ∃ n : ℕ, ∃ (x : Fin n → E) (y : Fin n → F), u = ∑ i, x i ⊗ₜ[K] y i := by
  obtain ⟨_,n,x,y,h,_⟩ := aE K u; exact ⟨n,x,y,h⟩
 have q : ∃ (x : Fin (Nat.find l) → E) (y : Fin (Nat.find l) → F), u = ∑ i,
  x i ⊗ₜ[K] y i := Nat.find_spec l
 have s : ∀ m < Nat.find l, ¬ ∃ (x : Fin m → E) (y : Fin m → F), u = ∑ i,
  x i ⊗ₜ[K] y i := fun m hm => Nat.find_min l hm
 generalize Nat.find l = n at q s
 obtain ⟨x,y,p⟩ := q; rcases n with _ | m
 · simp only [Finset.univ_eq_empty,sY] at p; exact M p
 have d : 0 < m + 1 := Nat.succ_pos m; have D : x ⟨0,d⟩ ≠ 0 := by
  intro h0; refine s m (Gu m) ⟨fun j => x j.succ,fun j => y j.succ,?_⟩
  rw [p,Gr]; change x ⟨0,d⟩ ⊗ₜ[K] _ + _ = _; rw [h0,TensorProduct.zero_tmul,zero_add]
 have H : LinearIndependent K y := by
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra v; push Not at v
  obtain ⟨j₀,A⟩ := v; have N : y j₀ = ∑ i ∈ Finset.univ.erase j₀, (-(c j₀)⁻¹ * c i) • y i := by
   have h1 : c j₀ • y j₀ + ∑ i ∈ Finset.univ.erase j₀, c i • y i = 0 := by
    rw [Gj _ (fun i => c i • y i) (mU j₀)]; exact hc
   have h2 : c j₀ • y j₀ = -(∑ i ∈ Finset.univ.erase j₀, c i • y i) := eq_neg_of_add_eq_zero_left h1
   have h3 := x8 ((c j₀)⁻¹ • ·) h2; rw [inv_smul_smul₀ A,smul_neg,sD,← Finset.sum_neg_distrib] at h3
   refine h3.trans (sC rfl fun i _ => ?_)
   rw [← neg_smul,smul_smul,neg_mul]
  have G : u = ∑ i ∈ Finset.univ.erase j₀, (x i + (-(c j₀)⁻¹ * c i) • x j₀) ⊗ₜ[K] y i := by
   rw [p,← Gj _ _ (mU j₀),N,TensorProduct.tmul_sum,← sA]
   refine sC rfl fun i _ => ?_
   rw [← TensorProduct.smul_tmul,TensorProduct.add_tmul,add_comm]
  set e : Fin m ≃ {i : Fin (m + 1) // i ∈ Finset.univ.erase j₀} := (Fintype.equivFinOfCardEq (by
    rw [Gk,Finset.card_erase_of_mem (mU j₀),cF,Nat.add_sub_cancel])).symm
  refine s m (Gu m)
   ⟨fun k => x (e k).1 + (-(c j₀)⁻¹ * c (e k).1) • x j₀,fun k => y (e k).1,?_⟩
  rw [G,← B3 (Finset.univ.erase j₀)]
  exact (Equiv.sum_comp e fun i => (x i.1 + (-(c j₀)⁻¹ * c i.1) • x j₀) ⊗ₜ[K] y i.1).symm
 set W : Submodule K F := Submodule.span K (range y)
 have : FD K W := FiniteDimensional.span_of_finite K (finite_range y)
 set bW : Module.Basis (Fin (m + 1)) K W := Module.Basis.span H
 set ψ0 : W →L[K] K := (bW.coord ⟨0,d⟩).toContinuousLinearMap
 obtain ⟨g,o,_⟩ := exists_extension_norm_eq W ψ0
 obtain ⟨f,_,J⟩ := exists_dual_vector K (x ⟨0,d⟩) (norm_ne_zero_iff.mpr D)
 set B : E →L[K] F →L[K] K := LinearMap.mkContinuous₂
   (LinearMap.mk₂ K (fun a b => f a * g b) (fun a₁ a₂ b => by simp [add_mul])
    (fun r a b => by simp [mul_assoc])
    (fun a b₁ b₂ => by simp [mul_add])
    (fun r a b => by simp [mul_left_comm]))
   (‖f‖ * ‖g‖)
   (fun a b => by
    dsimp
    rw [y1]
    calc ‖f a‖ * ‖g b‖ ≤ (‖f‖ * ‖a‖) * (‖g‖ * ‖b‖) :=
          mul_le_mul (f.le_opNorm a) (g.le_opNorm b) (nN _) (by positivity)
      _ = ‖f‖ * ‖g‖ * ‖a‖ * ‖b‖ := by ring)
 have z : TensorProduct.lift B.toLinearMap₁₂ u = (‖x ⟨0,d⟩‖ : K) := by
  rw [p,E1]; have w : ∀ i : Fin (m + 1), TensorProduct.lift B.toLinearMap₁₂ (x i ⊗ₜ[K] y i) =
    if i = ⟨0,d⟩ then (‖x ⟨0,d⟩‖ : K) else 0 := by
   intro i; have O : g (y i) = if i = ⟨0,d⟩ then 1 else 0 := by
    have t : y i ∈ W := Submodule.subset_span (mem_range_self i)
    have h1 : g (y i) = ψ0 ⟨y i,t⟩ := o ⟨y i,t⟩; have h2 : (⟨y i,t⟩ : W) = bW i := Subtype.ext
     (x8 Subtype.val (Module.Basis.span_apply H i).symm)
    rw [h1,h2]; change bW.coord ⟨0,d⟩ (bW i) = _
    simp only [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
   change f (x i) * g (y i) = _; rw [O]; split_ifs with hi
   · subst hi; rw [u2,J]
   · rw [u3]
  simp only [w,Finset.sum_ite_eq',mU,↓reduceIte]
 have C := aV K B u; rw [hu,u3,z,rO,abs_norm] at C; exact not_lt_of_ge C (E5.mpr D)
private structure PA (K : Type*) [RK K] (E F : Type*) [NG E] [NS K E] [NG F] [NS K F] where
 val : TP K E F
namespace PA
variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
 [NormedAddCommGroup F] [NormedSpace 𝕜 F]
private lemma ext {u v : PA 𝕜 E F} (h : u.val = v.val) : u = v := by cases u; cases v; congr
private instance : Zero (PA 𝕜 E F) := ⟨⟨0⟩⟩
private instance : Add (PA 𝕜 E F) := ⟨fun u v => ⟨u.val + v.val⟩⟩
private instance : Neg (PA 𝕜 E F) := ⟨fun u => ⟨-u.val⟩⟩
private instance : Sub (PA 𝕜 E F) := ⟨fun u v => ⟨u.val - v.val⟩⟩
private instance : SMul 𝕜 (PA 𝕜 E F) := ⟨fun c u => ⟨c • u.val⟩⟩
private instance : AddCommGroup (PA 𝕜 E F) where
 add_assoc a b c := ext (add_assoc a.val b.val c.val)
 zero_add a := ext (zero_add a.val)
 add_zero a := ext (u0 a.val)
 neg_add_cancel a := ext (neg_add_cancel a.val)
 add_comm a b := ext (add_comm a.val b.val)
 sub_eq_add_neg a b := ext (v2 a.val b.val)
 nsmul := nsmulRec
 zsmul := zsmulRec
private noncomputable instance : NG (PA 𝕜 E F) := AddGroupNorm.toNormedAddCommGroup
  { toFun := fun v => aD 𝕜 v.val
    map_zero' := aL 𝕜 E F
    add_le' := fun v w => aO 𝕜 v.val w.val
    neg' := fun v => aU 𝕜 v.val
    eq_zero_of_map_eq_zero' := fun _ hv => ext (aX 𝕜 hv) }
private lemma norm_def (u : PA 𝕜 E F) : ‖u‖ = aD 𝕜 u.val := rfl
private noncomputable instance : NS 𝕜 (PA 𝕜 E F) where
 one_smul u := ext (one_smul 𝕜 u.val)
 mul_smul a b u := ext (mul_smul a b u.val)
 smul_zero a := ext (smul_zero a)
 smul_add a u v := ext (smul_add a u.val v.val)
 add_smul a b u := ext (add_smul a b u.val)
 zero_smul u := ext (zero_smul 𝕜 u.val)
 norm_smul_le c u := (aT 𝕜 c u.val).le
private def ofTensor : TP 𝕜 E F ≃ₗ[𝕜] PA 𝕜 E F where
 toFun u := ⟨u⟩
 invFun u := u.val
 left_inv _ := rfl
 right_inv _ := rfl
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
private noncomputable def lift {G : Type*} [NG G] [NS 𝕜 G]
 (B : E →L[𝕜] F →L[𝕜] G) : PA 𝕜 E F →L[𝕜] G :=
 LinearMap.mkContinuous ((TensorProduct.lift B.toLinearMap₁₂).comp ofTensor.symm.toLinearMap)
  ‖B‖ (fun u => aV 𝕜 B u.val)
private lemma lift_tmul {G : Type*} [NG G] [NS 𝕜 G] (B : E →L[𝕜] F →L[𝕜] G) (x : E) (y : F) :
 lift B ⟨x ⊗ₜ[𝕜] y⟩ = B x y := rfl
private lemma norm_lift_le {G : Type*} [NG G] [NS 𝕜 G] (B : E →L[𝕜] F →L[𝕜] G) : ‖lift B‖ ≤ ‖B‖ :=
 D7 _ (nN B) _
end PA
private abbrev PT (K : Type*) [RK K] (E F : Type*) [NG E] [NS K E] [NG F] [NS K F] :=
 UniformSpace.Completion (PA K E F)
namespace PT
variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
 [NormedAddCommGroup F] [NormedSpace 𝕜 F]
private noncomputable def tm : E →L[𝕜] F →L[𝕜] PT 𝕜 E F := LinearMap.mkContinuous₂
  (LinearMap.mk₂ 𝕜 (fun x y => ((⟨x ⊗ₜ[𝕜] y⟩ : PA 𝕜 E F) : PT 𝕜 E F)) (fun x₁ x₂ y => by
    rw [← C2]; exact x8 _ (PA.ext (TensorProduct.add_tmul x₁ x₂ y)))
   (fun c x y => by
    rw [← H1]; exact x8 _ (PA.ext (TensorProduct.smul_tmul' c x y)))
   (fun x y₁ y₂ => by rw [← C2]; exact x8 _ (PA.ext (TensorProduct.tmul_add x y₁ y₂)))
   (fun c x y => by
    rw [← H1]
    exact x8 _ (PA.ext (TensorProduct.tmul_smul (r := c) x y))))
  1
  (fun x y => by
   change ‖((⟨x ⊗ₜ[𝕜] y⟩ : PA 𝕜 E F) : PT 𝕜 E F)‖ ≤ 1 * ‖x‖ * ‖y‖; rw [C4,PA.norm_def,u1]
   exact aJ 𝕜 x y)
private lemma tmul_def (x : E) (y : F) : tm (𝕜 := 𝕜) x y = ((⟨x ⊗ₜ[𝕜] y⟩ : PA 𝕜 E F) : PT 𝕜 E F) :=
 rfl
private lemma nt (x : E) (y : F) : ‖tm (𝕜 := 𝕜) x y‖ = ‖x‖ * ‖y‖ := by
 rw [tmul_def,C4,PA.norm_def,aW]
private lemma et {G : Type*} [NG G] [NS 𝕜 G] [T2Space G] {L1 L2 : PT 𝕜 E F →L[𝕜] G}
 (h : ∀ x y, L1 (tm x y) = L2 (tm x y)) : L1 = L2 := by
 ext u
 refine UniformSpace.Completion.induction_on u (isClosed_eq L1.continuous L2.continuous) ?_
 rintro ⟨v⟩; refine TensorProduct.induction_on v ?_ (fun x y => by simpa [tmul_def] using h x y) ?_
 · change L1 0 = L2 0; simp
 · intro v₁ v₂ h₁ h₂
   change L1 (((⟨v₁⟩ : PA 𝕜 E F) + ⟨v₂⟩ : PA 𝕜 E F)) = L2 (((⟨v₁⟩ : PA 𝕜 E F) + ⟨v₂⟩ : PA 𝕜 E F))
   rw [C2,map_add,map_add,h₁,h₂]
private noncomputable def lf {G : Type*} [NG G] [NS 𝕜 G] [CS G]
 (B : E →L[𝕜] F →L[𝕜] G) : PT 𝕜 E F →L[𝕜] G :=
 let L := PA.lift B; have hcont : Continuous (UniformSpace.Completion.extension L) :=
  UniformSpace.Completion.continuous_extension
 have hcoe : ∀ v : PA 𝕜 E F, UniformSpace.Completion.extension L v = L v :=
  UniformSpace.Completion.extension_coe L.uniformContinuous
 LinearMap.mkContinuous
  { toFun := UniformSpace.Completion.extension L
    map_add' := fun u₁ u₂ => by
     refine UniformSpace.Completion.induction_on₂ u₁ u₂
      (isClosed_eq (hcont.comp continuous_add)
       ((hcont.comp continuous_fst).add (hcont.comp continuous_snd))) fun v₁ v₂ => ?_
     rw [← C2,hcoe,hcoe,hcoe,map_add]
    map_smul' := fun c u => by
     refine UniformSpace.Completion.induction_on u
      (isClosed_eq (hcont.comp (continuous_const_smul c)) ((continuous_const_smul c).comp hcont))
       fun v => ?_
     simp only [C9,← H1,hcoe,map_smul] }
  ‖B‖ (fun u => by
   refine UniformSpace.Completion.induction_on u
    (isClosed_le (continuous_norm.comp hcont) (continuous_const.mul continuous_norm))
    fun v => ?_
   dsimp; rw [hcoe,C4]
   exact (L.le_opNorm v).trans
    (gR (PA.norm_lift_le B) (nN v)))
private lemma lt {G : Type*} [NG G] [NS 𝕜 G] [CS G] (B : E →L[𝕜] F →L[𝕜] G) (x : E) (y : F) :
 lf B (tm x y) = B x y := by
 rw [tmul_def]; exact (UniformSpace.Completion.extension_coe (PA.lift B).uniformContinuous _).trans
  (PA.lift_tmul B x y)
private lemma nl {G : Type*} [NG G] [NS 𝕜 G] [CS G] (B : E →L[𝕜] F →L[𝕜] G) : ‖lf B‖ ≤ ‖B‖ := by
 dsimp [lf]; exact D7 _ (nN B) _
private lemma ip.{u} {E' F' : Type u} [NG E'] [NS 𝕜 E'] [CS E'] [NG F'] [NS 𝕜 F'] [CS F'] :
 IP 𝕜 E' F' (PT 𝕜 E' F') := by
 refine ⟨tm,fun x y => (nt x y).le,fun G _ _ _ B => ?_⟩
 refine ⟨⟨lf B,lt B,fun L hL => et fun x y => by rw [hL,lt]⟩, fun L hL => ?_⟩
 have a : L = lf B := et fun x y => by rw [hL,lt]
 exact a ▸ nl B
private noncomputable def mp {E₁ F1 E₂ F2 : Type*} [NG E₁] [NS 𝕜 E₁] [NG F1] [NS 𝕜 F1] [NG E₂]
 [NS 𝕜 E₂]
 [NG F2] [NS 𝕜 F2]
 (S : E₁ →L[𝕜] E₂) (T : F1 →L[𝕜] F2) :
 PT 𝕜 E₁ F1 →L[𝕜] PT 𝕜 E₂ F2 :=
 lf <| LinearMap.mkContinuous₂ (LinearMap.mk₂ 𝕜 (fun x y => tm (S x) (T y))
   (fun x₁ x₂ y => by simp [map_add])
   (fun c x y => by simp [map_smul])
   (fun x y₁ y₂ => by simp [map_add])
   (fun c x y => by simp [map_smul]))
  (‖S‖ * ‖T‖)
  (fun x y => by
   dsimp
   rw [nt]
   calc ‖S x‖ * ‖T y‖ ≤ (‖S‖ * ‖x‖) * (‖T‖ * ‖y‖) :=
         mul_le_mul (S.le_opNorm x) (T.le_opNorm y) (nN _) (by positivity)
     _ = ‖S‖ * ‖T‖ * ‖x‖ * ‖y‖ := by ring)
private lemma mt {E₁ F1 E₂ F2 : Type*} [NG E₁] [NS 𝕜 E₁] [NG F1] [NS 𝕜 F1] [NG E₂] [NS 𝕜 E₂] [NG F2]
 [NS 𝕜 F2]
 (S : E₁ →L[𝕜] E₂) (T : F1 →L[𝕜] F2) (x : E₁) (y : F1) :
 mp S T (tm x y) = tm (S x) (T y) :=
 lt _ x y
private lemma map_comp {E₁ F1 E₂ F2 E₃ F₃ : Type*} [NG E₁] [NS 𝕜 E₁] [NG F1] [NS 𝕜 F1] [NG E₂]
 [NS 𝕜 E₂]
 [NG F2] [NS 𝕜 F2]
 [NG E₃] [NS 𝕜 E₃]
 [NG F₃] [NS 𝕜 F₃]
 (S2 : E₂ →L[𝕜] E₃) (T2 : F2 →L[𝕜] F₃)
 (S1 : E₁ →L[𝕜] E₂) (T1 : F1 →L[𝕜] F2) :
 (mp S2 T2).comp (mp S1 T1) = mp (S2.comp S1) (T2.comp T1) :=
 et fun x y => by simp [mt]
private lemma map_id : mp (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.id 𝕜 F) =
  ContinuousLinearMap.id 𝕜 (PT 𝕜 E F) :=
 et fun x y => by simp [mt]
end PT

/-- Existence of a completed projective tensor product `E ⊗̂_π F` in `Type u`. -/
theorem exists_isProjectiveTensor.{u} (𝕜 : Type*) [RCLike 𝕜] (E F : Type u) [NormedAddCommGroup E]
 [NormedSpace 𝕜 E] [CompleteSpace E]
 [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
 ∃ (P : Type u) (_ : NormedAddCommGroup P) (_ : NormedSpace 𝕜 P) (hC : CompleteSpace P),
  @IsProjectiveTensor 𝕜 _ E F P _ _ _ _ _ _ _ _ hC :=
 ⟨PT 𝕜 E F, inferInstance, inferInstance, inferInstance, PT.ip⟩
private noncomputable def aY.{u} {K : Type*} [RK K] {E F P1 P2 : Type u} [NG E] [NS K E] [CS E]
 [NG F] [NS K F] [CS F]
 [NG P1] [NS K P1] [CS P1]
 [NG P2] [NS K P2] [CS P2]
 (h₁ : IP K E F P1) (h₂ : IP K E F P2) :
 P1 ≃ₗᵢ[K] P2 := by
 let ι1 := h₁.choose; have m := h₁.choose_spec.1; have f := h₁.choose_spec.2; let ι2 := h₂.choose
 have o := h₂.choose_spec.1; have e := h₂.choose_spec.2; have k : ‖ι1‖ ≤ 1 := D1 ι1 z0 fun x => by
   rw [u1]; exact D1 (ι1 x) (nN x) fun y => m x y
 have i : ‖ι2‖ ≤ 1 := D1 ι2 z0 fun x => by rw [u1]; exact D1 (ι2 x) (nN x) fun y => o x y
 let a : P1 →L[K] P2 := (f P2 ι2).1.choose
 have h : ∀ x y, a (ι1 x y) = ι2 x y := (f P2 ι2).1.choose_spec.1
 have l : ‖a‖ ≤ 1 := ((f P2 ι2).2 a h).trans i; let b : P2 →L[K] P1 := (e P1 ι1).1.choose
 have g : ∀ x y, b (ι2 x y) = ι1 x y := (e P1 ι1).1.choose_spec.1
 have n : ‖b‖ ≤ 1 := ((e P1 ι1).2 b g).trans k
 have d : b.comp a = ContinuousLinearMap.id K P1 := by
  have c := (f P1 ι1).1.choose_spec.2; have h1 : b.comp a = (f P1 ι1).1.choose :=
   c (b.comp a) fun x y => by change b (a _) = _; rw [h,g]
  have h2 : ContinuousLinearMap.id K P1 = (f P1 ι1).1.choose := c (ContinuousLinearMap.id K P1)
   fun _ _ => rfl
  exact h1.trans h2.symm
 have j : a.comp b = ContinuousLinearMap.id K P2 := by
  have c := (e P2 ι2).1.choose_spec.2; have h1 : a.comp b = (e P2 ι2).1.choose :=
   c (a.comp b) fun x y => by change a (b _) = _; rw [g,h]
  have h2 : ContinuousLinearMap.id K P2 = (e P2 ι2).1.choose := c (ContinuousLinearMap.id K P2)
   fun _ _ => rfl
  exact h1.trans h2.symm
 exact
  { toLinearEquiv :=
     { toLinearMap := a.toLinearMap
       invFun := b
       left_inv := fun u => congrFun (x8 DFunLike.coe d) u
       right_inv := fun v => congrFun (x8 DFunLike.coe j) v }
    norm_map' := fun u => v8 ((a.le_opNorm u).trans ((gR l (nN u)).trans_eq (u1 _)))
     (calc ‖u‖ = ‖b (a u)‖ := by
            rw [show b (a u) = (b.comp a) u from rfl,d]; rfl
        _ ≤ ‖b‖ * ‖a u‖ := b.le_opNorm _
        _ ≤ 1 * ‖a u‖ := gR n (nN _)
        _ = ‖a u‖ := u1 _) }
private lemma IsomorphicallyEmbeds.trans {K : Type*} [RK K] {E F G : Type*} [NG E] [NS K E] [NG F]
 [NS K F] [NG G]
 [NS K G]
 (h₁ : IE K E F) (h₂ : IE K F G) :
 IE K E G := by
 obtain ⟨T1,c₁,a,c⟩ := h₁; obtain ⟨T2,c₂,b,d⟩ := h₂; exact ⟨T2.comp T1, c₂ * c₁, u7 b a, fun x => by
  calc c₂ * c₁ * ‖x‖ = c₂ * (c₁ * ‖x‖) := u4 _ _ _
    _ ≤ c₂ * ‖T1 x‖ := gL (c x) b.le
    _ ≤ ‖T2 (T1 x)‖ := d (T1 x)⟩
private lemma IE.oe {K : Type*} [RK K] {E F : Type*} [NG E] [NS K E] [NG F] [NS K F] (e : E ≃L[K] F)
 :
 IE K E F := by
 refine ⟨e.toContinuousLinearMap,(max ‖(e.symm : F →L[K] E)‖ 1)⁻¹,by positivity,fun x => ?_⟩
 rw [inv_mul_eq_div,div_le_iff₀' (by positivity)]
 calc ‖x‖ = ‖e.symm (e x)‖ := by rw [e.symm_apply_apply]
   _ ≤ ‖(e.symm : F →L[K] E)‖ * ‖e x‖ := (e.symm : F →L[K] E).le_opNorm (e x)
   _ ≤ max ‖(e.symm : F →L[K] E)‖ 1 * ‖e x‖ := gR (x2 _ _) (nN _)
private lemma IsComplementedSubspace.isomorphicallyEmbeds {K : Type*} [RK K] {E F : Type*} [NG E]
 [NS K E] [NG F] [NS K F]
 (h : IC K E F) : IE K E F := by
 obtain ⟨J,R,a⟩ := h; refine ⟨J,(max ‖R‖ 1)⁻¹,by positivity,fun x => ?_⟩
 rw [inv_mul_eq_div,div_le_iff₀' (by positivity)]
 calc ‖x‖ = ‖R (J x)‖ := by rw [a x]
   _ ≤ ‖R‖ * ‖J x‖ := R.le_opNorm (J x)
   _ ≤ max ‖R‖ 1 * ‖J x‖ := gR (x2 _ _) (nN _)
private lemma IC.pt {K : Type*} [RK K] {E₁ E₂ F1 F2 : Type*} [NG E₁] [NS K E₁] [NG E₂] [NS K E₂]
 [NG F1] [NS K F1]
 [NG F2] [NS K F2]
 (hE : IC K E₁ E₂) (hF : IC K F1 F2) :
 IC K (PT K E₁ F1) (PT K E₂ F2) := by
 obtain ⟨JE,RE,a⟩ := hE; obtain ⟨JF,RF,b⟩ := hF; refine ⟨PT.mp JE JF,PT.mp RE RF,fun u => ?_⟩
 change ((PT.mp RE RF).comp (PT.mp JE JF)) u = u; rw [PT.map_comp,
  show RE.comp JE = ContinuousLinearMap.id K E₁ by ext x; exact a x,
  show RF.comp JF = ContinuousLinearMap.id K F1 by ext y; exact b y,
  PT.map_id]
 rfl
private lemma aZ (K : Type*) [RK K] (A Y : Type*) [NG A] [NS K A] [CS A] [NG Y] [NS K Y]
 [Nontrivial Y] :
 IC K A (PT K A Y) := by
 obtain ⟨y₀,b⟩ := exists_ne (0 : Y)
 obtain ⟨g,_,hψ⟩ := exists_dual_vector K y₀ (norm_ne_zero_iff.mpr b)
 set y₁ : Y := (‖y₀‖ : K)⁻¹ • y₀; have d : g y₁ = 1 := by
  simp only [y₁,map_smul,hψ,qM]; exact H7 (by exact_mod_cast (E5.mpr b).ne')
 set J : A →L[K] PT K A Y := (PT.tm (𝕜 := K)).flip y₁; set R : PT K A Y →L[K] A := PT.lf <|
  LinearMap.mkContinuous₂ (LinearMap.mk₂ K (fun a y => g y • a) (fun a₁ a₂ y => by simp [smul_add])
    (fun c a y => smul_comm (g y) c a)
    (fun a y₁ y₂ => by simp [add_smul])
    (fun c a y => by simp [mul_smul]))
   ‖g‖ (fun a y => by
    dsimp
    rw [y3,u5 ‖g y‖,u4]; exact (gL (g.le_opNorm y) (nN a)).trans_eq (by ring))
 refine ⟨J,R,fun a => ?_⟩
 change R (PT.tm a y₁) = a; rw [PT.lt]; change g y₁ • a = a; rw [d,one_smul]
private noncomputable def a0 (K : Type*) [RK K] (E : Type*) [NG E] [NS K E] (F : ℕ → Type*)
 [∀ n, NG (F n)] [∀ n, NS K (F n)] :
 PT K E (lp F 1) ≃ₗᵢ[K] lp (fun n => PT K E (F n)) 1 := by
 have o : ∀ (x : E) (y : lp F 1), Memℓp (fun n => PT.tm (𝕜 := K) x (y n)) 1 := by
  intro x y; rw [memℓp_gen_iff z1]
  have hy : Sm fun n => ‖y n‖ := by simpa using (lp.memℓp y).summable z1
  simpa [PT.nt] using hy.mul_left ‖x‖
 set B : E →L[K] lp F 1 →L[K] lp (fun n => PT K E (F n)) 1 := LinearMap.mkContinuous₂
   (LinearMap.mk₂ K (fun x y => ⟨fun n => PT.tm x (y n),o x y⟩)
    (fun x₁ x₂ y => lp.ext (funext fun n => congrFun (x8 DFunLike.coe
      (map_add (PT.tm (𝕜 := K)) x₁ x₂)) (y n)))
    (fun c x y => lp.ext (funext fun n => congrFun (x8 DFunLike.coe (map_smul (PT.tm (𝕜 := K)) c x))
      (y n)))
    (fun x y₁ y₂ => lp.ext (funext fun n => map_add (PT.tm (𝕜 := K) x) _ _))
    (fun c x y => lp.ext (funext fun n => map_smul (PT.tm (𝕜 := K) x) c (y n))))
   1 (fun x y => by
    dsimp
    rw [u1,lW z1,lW z1]; simp only [Gc, j9, v3, inv_one, PT.nt, tsum_mul_left,
     le_refl])
 set Φ := PT.lf B; have j : ‖Φ‖ ≤ 1 := (PT.nl B).trans (H2 _ z0 _)
 set ιF : ∀ n, F n →L[K] lp F 1 := fun n => LinearMap.mkContinuous
   { toFun := fun v => lp.single 1 n v
     map_add' := fun v₁ v₂ => by ext k; by_cases h : k = n <;> simp [lp.single_apply,h]
     map_smul' := fun c v => by ext k; by_cases h : k = n <;> simp [lp.single_apply,h] }
   1 (fun v => by dsimp; rw [u1,lp.norm_single z1])
 set J : ∀ n, PT K E (F n) →L[K] PT K E (lp F 1) :=
  fun n => PT.mp (ContinuousLinearMap.id K E) (ιF n)
 have l : ∀ n, ‖J n‖ ≤ 1 := fun n => by
  refine (PT.nl _).trans ?_
  refine (H2 _ (by positivity) _).trans ?_
  calc ‖ContinuousLinearMap.id K E‖ * ‖ιF n‖
    ≤ 1 * 1 := mul_le_mul ContinuousLinearMap.norm_id_le (D7 _ z0 _) (nN _) z0
    _ = 1 := u1 1
 have a : ∀ w : lp (fun n => PT K E (F n)) 1, Sm fun n => ‖J n (w n)‖ := fun w => by
  have hw : Sm fun n => ‖w n‖ := by simpa using (lp.memℓp w).summable z1
  exact Summable.of_nonneg_of_le (fun _ => nN _)
   (fun n => ((J n).le_opNorm _).trans ((gR (l n) (nN _)).trans_eq (u1 _))) hw
 set Ψ : lp (fun n => PT K E (F n)) 1 →L[K] PT K E (lp F 1) := LinearMap.mkContinuous
   { toFun := fun w => ∑' n, J n (w n)
     map_add' := fun w1 w2 => by
      simp_rw [lp.coeFn_add,pA,map_add]
      exact (H0 (a w1)).tsum_add (H0 (a w2))
     map_smul' := fun c w => by
      simp_rw [lp.coeFn_smul,pS,map_smul,C9]
      exact ((H0 (a w)).hasSum.const_smul c).tsum_eq }
   1 (fun w => by
    dsimp
    rw [u1,lW z1]; simp only [Gc,j9,v3,inv_one]
    have hw : Sm fun n => ‖w n‖ := by simpa using (lp.memℓp w).summable z1
    exact (H8 (a w)).trans
     (G9 (fun n => ((J n).le_opNorm _).trans ((gR (l n) (nN _)).trans_eq (u1 _)))
      (a w) hw))
 have r : ‖Ψ‖ ≤ 1 := D7 _ z0 _; have d : Ψ.comp Φ = ContinuousLinearMap.id K _ := by
  refine PT.et fun x y => ?_
  rw [C0,PT.lt]; change ∑' n, J n (PT.tm x (y n)) = PT.tm x y
  have g : ∀ n, J n (PT.tm x (y n)) = PT.tm x (lp.single 1 n (y n)) := fun n => by simp [J,PT.mt,ιF]
  simp_rw [g]; have e : HasSum (fun n => lp.single 1 n (y n)) y := lp.hasSum_single q9 y
  exact (e.map (PT.tm (𝕜 := K) x) (PT.tm (𝕜 := K) x).continuous).tsum_eq
 have i : ∀ w, Φ (Ψ w) = w := by
  intro w; have q : HasSum (fun n => J n (w n)) (Ψ w) := (H0 (a w)).hasSum
  have f : HasSum (fun n => Φ (J n (w n))) (Φ (Ψ w)) := q.map Φ Φ.continuous
  have b : ∀ n, Φ (J n (w n)) = lp.single 1 n (w n) := by
   intro n; have s : Φ.comp (J n) = (LinearMap.mkContinuous
     { toFun := fun u => lp.single 1 n u
       map_add' := fun u₁ u₂ => by ext k; by_cases h : k = n <;> simp [lp.single_apply,h]
       map_smul' := fun c u => by ext k; by_cases h : k = n <;> simp [lp.single_apply,h] }
     1 (fun u => by dsimp; rw [u1,lp.norm_single z1]) :
     PT K E (F n) →L[K] lp (fun k => PT K E (F k)) 1) := by
    refine PT.et fun x v => ?_
    ext k
    simp only [C0,J,PT.mt,D2,Φ,PT.lt,LinearMap.mkContinuous_apply,D5,D6,lp.single_apply]
    change PT.tm x (lp.single 1 n v k) = lp.single (E := fun m => PT K E (F m)) 1 n
      (PT.tm x v) k
    by_cases hk : k = n
    · subst hk; simp
    · simp [hk]
   exact congrFun (x8 DFunLike.coe s) (w n)
  simp_rw [b] at f; exact f.unique (lp.hasSum_single q9 w)
 exact
  { toLinearEquiv :=
     { toLinearMap := Φ.toLinearMap
       invFun := Ψ
       left_inv := fun u => congrFun (x8 DFunLike.coe d) u
       right_inv := i }
    norm_map' := fun u => v8 ((Φ.le_opNorm u).trans ((gR j (nN u)).trans_eq (u1 _)))
     (calc ‖u‖ = ‖Ψ (Φ u)‖ := by
            rw [show Ψ (Φ u) = (Ψ.comp Φ) u from rfl,d]; rfl
        _ ≤ ‖Ψ‖ * ‖Φ u‖ := Ψ.le_opNorm _
        _ ≤ 1 * ‖Φ u‖ := gR r (nN _)
        _ = ‖Φ u‖ := u1 _) }
private lemma a1 {W α' G' : Type*} [MS W] [NG G'] (m : Measure W) (S : Finset α')
 (u : α' → Lp G' 1 m) :
 ((∑ i ∈ S, u i : Lp G' 1 m) : W → G') =ᵐ[m] fun w => ∑ i ∈ S, (u i : W → G') w := by
 classical
 induction S using Finset.induction_on with
 | empty => filter_upwards [lZ G' 1 m] with _ hω; simpa using hω
 | @insert a S ha ih =>
  rw [sI ha]; filter_upwards [lB (u a) (∑ i ∈ S, u i), ih] with w h1 h2; rw [h1,pA,h2,sI ha]
private lemma a2 {W E : Type*} [MS W] [NG E] {u : Measure W} (s : SF W E) (hs : Ig s u) :
 ‖(mY.mpr hs).toLp s‖ = ∑ v ∈ s.range, ‖v‖ * (u (s ⁻¹' {v})).toReal := by
 classical
 rw [lT,F3]; have a : (∫⁻ o, ‖s o‖ₑ ∂u) = ∑ v ∈ s.range, ‖v‖ₑ * u (s ⁻¹' {v}) := by
  have hd : (s.range : Set E).PairwiseDisjoint (fun v : E => s ⁻¹' {v}) :=
   fun v₁ _ v₂ _ c => dL.mpr fun _ h₁ h₂ => c ((F6.mp h₁).symm.trans (F6.mp h₂))
  have hu : (⋃ v ∈ s.range, s ⁻¹' {v}) = univ := by ext o; simp
  have h1 := G7 (μ := u) (f := fun o => ‖s o‖ₑ) hd
   (fun v _ => s.measurableSet_fiber v)
  rw [hu,Gt] at h1; rw [h1]; refine sC rfl fun v _ => ?_
  rw [lG (s.measurableSet_fiber v) (fun o hω => show ‖s o‖ₑ = ‖v‖ₑ by rw [F6.mp hω]), lK]
 have b : (∑ v ∈ s.range, ‖v‖ₑ * u (s ⁻¹' {v})) ≠ ⊤ := by rw [← a]; exact hs.2.ne
 rw [a, Gl fun v hv => nT b
  (sO (f := fun w => ‖w‖ₑ * u (s ⁻¹' {w})) (fun _ _ => bot_le) hv)]
 exact sC rfl fun v _ => by rw [tU,toReal_enorm]
private lemma a3 {W : Type*} [MS W] (K : Type*) [RK K] (μ : Measure W) (E : Type*) [NG E] [NS K E]
 [CS E]
 (h7 : ∀ {s : SF W E} (_ : Ig s μ) {S : Set W} (_ : MT S) {v : E} (_ : v ≠ 0)
  (_ : ∀ w ∈ S, s w = v), μ S ≠ ⊤)
 {B : E →L[K] Lp K 1 μ →L[K] Lp E 1 μ}
 (hh : ∀ (x : E) (g : Lp K 1 μ), (B x g : W → E) =ᵐ[μ] fun w => (g : W → K) w • x)
 (Φ : PT K E (Lp K 1 μ) →L[K] Lp E 1 μ)
 (hΦ_tmul : ∀ (x : E) (g : Lp K 1 μ), Φ (PT.tm x g) = B x g)
 (ind1 : Set W → Lp K 1 μ)
 (ho : ∀ {S : Set W} (h6 : MT S) (h9 : μ S ≠ ⊤), ind1 S = indicatorConstLp 1 h6 h9 (1 : K))
 (ψSimple : {s : SF W E // Ig s μ} → PT K E (Lp K 1 μ))
 [DecidableEq E]
 (hψ_def : ∀ s, ψSimple s = ∑ v ∈ s.1.range, if v = 0 then 0 else PT.tm v (ind1 (s.1 ⁻¹' {v})))
 (hψ_ind : ∀ (x : E) (S : Set W) (h6 : MT S) (h9 : μ S ≠ ⊤)
  (h8 : Ig (SimpleFunc.piecewise S h6 (SimpleFunc.const W x) 0) μ),
  ψSimple ⟨SimpleFunc.piecewise S h6 (SimpleFunc.const W x) 0, h8⟩ = PT.tm x
   (indicatorConstLp 1 h6 h9 (1 : K)))
 (hψ_add : ∀ s1 s2 : {s : SF W E // Ig s μ}, ψSimple ⟨s1.1 + s2.1,s1.2.add s2.2⟩ = ψSimple s1 +
  ψSimple s2)
 (hψ_smul : ∀ (c : K) (s : {s : SF W E // Ig s μ}), ψSimple ⟨c • s.1,s.2.smul c⟩ = c • ψSimple s)
 (hψ_norm : ∀ s : {s : SF W E // Ig s μ}, ‖ψSimple s‖ ≤ ‖(mY.mpr s.2).toLp s.1‖) :
 ∃ Ψ : Lp E 1 μ →L[K] PT K E (Lp K 1 μ), (∀ f, ‖Ψ f‖ ≤ ‖f‖) ∧ (∀ f, Φ (Ψ f) = f) ∧
  ∀ (x : E) (S : Set W) (h6 : MT S) (h9 : μ S ≠ ⊤), Ψ
   (Φ (PT.tm x (indicatorConstLp 1 h6 h9 (1 : K)))) =
    PT.tm x (indicatorConstLp 1 h6 h9 (1 : K)) := by
 classical
 have J : ∀ s1 s2 : {s : SF W E // Ig s μ},
  (s1.1 : W → E) =ᵐ[μ] s2.1 → ψSimple s1 = ψSimple s2 := by
  intro s1 s2 hY; have y : ∀ s : {s : SF W E // Ig s μ},
   ψSimple ⟨-s.1,s.2.neg⟩ = -ψSimple s := fun s =>
   eq_neg_of_add_eq_zero_left (by
    rw [← hψ_add]; refine norm_le_zero_iff.mp ((hψ_norm _).trans ?_)
    have hO : MemLp ((-s.1 + s.1 : SF W E) : W → E) 1 μ := mY.mpr (s.2.neg.add s.2)
    have hz : hO.toLp ((-s.1 + s.1 : SF W E) : W → E) = 0 := by
     rw [lE]; filter_upwards [hO.coeFn_toLp, lZ E 1 μ] with w a b
     exact a.trans (by rw [b]; exact neg_add_cancel (s.1 w))
    rw [hz,y2])
  refine sub_eq_zero.mp (norm_le_zero_iff.mp ?_)
  have hD : ψSimple s1 - ψSimple s2 = ψSimple ⟨s1.1 + (-s2.1),s1.2.add s2.2.neg⟩ := by
   rw [v2,← y s2,← hψ_add]
  rw [hD]; refine (hψ_norm _).trans (v0 ?_)
  rw [lT, eLpNorm_congr_ae (f := ((s1.1 + -s2.1 : SF W E) : W → E))
   (g := 0) (hY.mono fun w hω => by simp [hω]), eLpNorm_zero,
   Gb]
 have q : ∀ s1 s2 : {s : SF W E // Ig s μ}, ‖ψSimple s1 - ψSimple s2‖ ≤
   ‖MemLp.toLp s1.1 (mY.mpr s1.2) - MemLp.toLp s2.1 (mY.mpr s2.2)‖ := by
  intro s1 s2; have y := hψ_add ⟨s1.1 + (-s2.1),s1.2.add s2.2.neg⟩ s2
  have V : ψSimple ⟨s1.1 + (-s2.1) + s2.1,(s1.2.add s2.2.neg).add s2.2⟩ = ψSimple s1 :=
   J _ _ (aA _ fun w => by simp)
  rw [V] at y; rw [show ψSimple s1 - ψSimple s2 = ψSimple ⟨s1.1 + (-s2.1),s1.2.add s2.2.neg⟩ from
   (eq_sub_of_add_eq y.symm).symm]
  refine (hψ_norm _).trans_eq ?_
  congr 1; rw [lE]; filter_upwards [(mY.mpr (s1.2.add s2.2.neg)).coeFn_toLp, Lp.coeFn_sub
   (MemLp.toLp s1.1 (mY.mpr s1.2)) (MemLp.toLp s2.1 (mY.mpr s2.2)),
   (mY.mpr s1.2).coeFn_toLp,
   (mY.mpr s2.2).coeFn_toLp] with w h1 h2 h3 h4
  exact h1.trans (by rw [h2,Pi.sub_apply,h3,h4]; simp [sub_eq_add_neg])
 have T : ∀ s : {s : SF W E // Ig s μ}, Φ (ψSimple s) = MemLp.toLp s.1 (mY.mpr s.2) := by
  intro s; rw [hψ_def s,E1,lE]; have F := a1 (G' := E) μ s.1.range fun v => Φ
   (if v = 0 then 0 else PT.tm v (ind1 (s.1 ⁻¹' ({v} : Set E))))
  have z : ∀ v ∈ s.1.range, ∀ᵐ w ∂μ, (Φ (if v = 0 then 0 else PT.tm v (ind1 (s.1 ⁻¹' {v}))) : W → E)
   w = (s.1 ⁻¹' {v}).indicator (fun _ => v) w := by
   intro v _; by_cases hv : v = 0
   · subst hv; simp only [↓reduceIte,map_zero]
     exact (lZ E 1 μ).mono fun _ h => h.trans (by simp)
   · have hI := h7 s.2 (s.1.measurableSet_fiber v) hv fun _ h => h
     rw [x6 hv,ho (s.1.measurableSet_fiber v) hI,hΦ_tmul]
     have U : (indicatorConstLp 1 (s.1.measurableSet_fiber v) hI (1 : K) : W → K) =ᵐ[μ]
      (s.1 ⁻¹' {v}).indicator (fun _ => (1 : K)) := iF
     filter_upwards [hh v _, U] with w h1 h2
     rw [h1,h2]; by_cases hω : w ∈ s.1 ⁻¹' {v} <;> simp [hω]
  filter_upwards [F, (s.1.range.eventually_all.mpr z), (mY.mpr s.2).coeFn_toLp] with w h1 h2 h3
  rw [h1, h3, sC rfl fun v hv => h2 v hv, sE (f := fun v => (s.1 ⁻¹' {v}).indicator (fun _ => v) w)
   (s.1 w) (fun v _ A => F7 (s := s.1 ⁻¹' {v}) (fun h => A (F6.mp (mem_preimage.mp h)).symm)
     (fun _ => v))
    (fun h => absurd (s.1.mem_range_self w) h),
   iM (s := s.1 ⁻¹' {s.1 w}) (mem_preimage.mpr (mem_singleton _)) _]
 have d : ∀ f : Lp E 1 μ, ∃ seq : ℕ → {s : SF W E // Ig s μ}, Tendsto
  (fun n => MemLp.toLp (seq n).1 (mY.mpr (seq n).2)) atTop (𝓝 f) := by
  intro f; have hd := Lp.simpleFunc.dense (E := E) (p := 1) (μ := μ) q9
  have l : ∀ n : ℕ, ∃ s : {s : SF W E // Ig s μ},
   ‖f - MemLp.toLp s.1 (mY.mpr s.2)‖ < ((n : R) + 1)⁻¹ := by
   intro n; obtain ⟨g,k0,k1⟩ := Metric.mem_closure_iff.mp (hd f) ((n : R) + 1)⁻¹ (by positivity)
   let gs : Lp.simpleFunc E 1 μ := ⟨g,k0⟩; let sf : SF W E := Lp.simpleFunc.toSimpleFunc gs
   have t : (sf : W → E) =ᵐ[μ] (g : W → E) := D9 gs; have j : Ig sf μ := mY.mp ((lP g).ae_eq t.symm)
   refine ⟨⟨sf,j⟩, ?_⟩
   have P : g = MemLp.toLp sf (mY.mpr j) := by
    rw [lE]; exact t.symm.trans (mY.mpr j).coeFn_toLp.symm
   rwa [← P,← y5]
  choose seq l using l
  refine ⟨seq,tP.mpr fun e hε => ?_⟩
  obtain ⟨N,hN⟩ := q8 hε; refine ⟨N,fun n hn => ?_⟩
  rw [y5,y4]; refine (l n).trans (lX ?_ (by simpa [one_div] using hN))
  exact inv_anti₀ (by positivity) (by exact_mod_cast C7 hn 1)
 have r : ∀ (f : Lp E 1 μ) (seq : ℕ → {s : SF W E // Ig s μ}), Tendsto
  (fun n => MemLp.toLp (seq n).1 (mY.mpr (seq n).2)) atTop (𝓝 f) →
  ∃ u : PT K E (Lp K 1 μ), Tendsto (fun n => ψSimple (seq n)) atTop (𝓝 u) := by
  intro f seq l; refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun e hε => ?_)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp l.cauchySeq e hε; exact ⟨N, fun m hm n hn => by
   rw [y5]; exact (q (seq m) (seq n)).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)⟩
 let k : Lp E 1 μ → PT K E (Lp K 1 μ) := fun f => (r f (d f).choose (d f).choose_spec).choose
 have i : ∀ (f : Lp E 1 μ) (seq : ℕ → {s : SF W E // Ig s μ}), Tendsto
  (fun n => MemLp.toLp (seq n).1 (mY.mpr (seq n).2))
   atTop (𝓝 f) → Tendsto (fun n => ψSimple (seq n)) atTop (𝓝 (k f)) := by
  intro f seq l; have h0 := (r f (d f).choose (d f).choose_spec).choose_spec
  have Y : Tendsto (fun n => ψSimple (seq n) - ψSimple ((d f).choose n)) atTop (𝓝 0) :=
   squeeze_zero_norm (fun n => q (seq n) ((d f).choose n))
    (by simpa using (l.sub (d f).choose_spec).norm)
  simpa using Y.add h0
 have o : ∀ f : Lp E 1 μ, ‖k f‖ ≤ ‖f‖ := fun f => by
  have h1 := (i f (d f).choose (d f).choose_spec).norm; have h2 := (d f).choose_spec.norm
  exact le_of_tendsto_of_tendsto h1 h2 (j8 fun n => hψ_norm _)
 have H : ∀ f1 f2 : Lp E 1 μ, k (f1 + f2) = k f1 + k f2 := fun f1 f2 => by
  let s1 := (d f1).choose; let s2 := (d f2).choose
  let s12 : ℕ → {s : SF W E // Ig s μ} := fun n => ⟨(s1 n).1 + (s2 n).1,(s1 n).2.add (s2 n).2⟩
  have G : ∀ n, MemLp.toLp (s12 n).1 (mY.mpr (s12 n).2) = MemLp.toLp (s1 n).1 (mY.mpr (s1 n).2) +
    MemLp.toLp (s2 n).1 (mY.mpr (s2 n).2) := fun n => by
   rw [lE]; filter_upwards [(mY.mpr (s12 n).2).coeFn_toLp, lB
    (MemLp.toLp (s1 n).1 (mY.mpr (s1 n).2)) (MemLp.toLp (s2 n).1 (mY.mpr (s2 n).2)),
    (mY.mpr (s1 n).2).coeFn_toLp,
    (mY.mpr (s2 n).2).coeFn_toLp] with w h1 h2 h3 h4
   rw [h1,h2,pA,h3,h4]; rfl
  have O := i (f1 + f2) s12 (by simp_rw [G]; exact (d f1).choose_spec.add (d f2).choose_spec)
  have hG := (i f1 s1 (d f1).choose_spec).add (i f2 s2 (d f2).choose_spec)
  simp_rw [s12,hψ_add] at O; exact B1 O hG
 have D : ∀ (c : K) (f : Lp E 1 μ), k (c • f) = c • k f := fun c f => by
  let s := (d f).choose; let cs : ℕ → {sf : SF W E // Ig sf μ} :=
   fun n => ⟨c • (s n).1,(s n).2.smul c⟩
  have G : ∀ n, MemLp.toLp (cs n).1 (mY.mpr (cs n).2) =
   c • MemLp.toLp (s n).1 (mY.mpr (s n).2) := fun n => by
   rw [lE]; filter_upwards [(mY.mpr (cs n).2).coeFn_toLp, lS c
    (MemLp.toLp (s n).1 (mY.mpr (s n).2)),
    (mY.mpr (s n).2).coeFn_toLp] with w h1 h2 h3
   rw [h1,h2,pS,h3]; rfl
  have h1 := i (c • f) cs (by simp_rw [G]; exact (d f).choose_spec.const_smul c)
  simp_rw [cs,hψ_smul] at h1; exact B1 h1 ((i f s (d f).choose_spec).const_smul c)
 set Ψ : Lp E 1 μ →L[K] PT K E (Lp K 1 μ) := LinearMap.mkContinuous
   { toFun := k, map_add' := H, map_smul' := D }
   1 (fun f => by simpa using o f)
 have Q : ∀ f : Lp E 1 μ, Φ (Ψ f) = f := fun f => by
  have h1 := (Φ.continuous.tendsto (Ψ f)).comp (i f (d f).choose (d f).choose_spec)
  simp_rw [Function.comp_def,T] at h1; exact B1 h1 (d f).choose_spec
 refine ⟨Ψ,o,Q,fun x S h6 h9 => ?_⟩
 let sf : SF W E := SimpleFunc.piecewise S h6 (SimpleFunc.const W x) 0; have j : Ig sf μ := by
  have X : ∀ w ∉ S, (sf : W → E) w = 0 := fun w hω => by simp [sf,SimpleFunc.piecewise_apply,hω]
  have hW : Ig (S.indicator (sf : W → E)) μ := by
   have V : S.indicator (sf : W → E) = S.indicator (fun _ => x) := by
    ext w; by_cases hω : w ∈ S <;> simp [sf,hω]
   rw [V]; exact (integrable_indicator_iff h6).mpr (y0 (C := x) h9)
  refine hW.congr (aA _ fun w => ?_)
  by_cases hω : w ∈ S <;> simp [hω,X]
 have G : Φ (PT.tm x (indicatorConstLp 1 h6 h9 (1 : K))) = (mY.mpr j).toLp sf := by
  rw [hΦ_tmul,lE]; have Z : (indicatorConstLp 1 h6 h9 (1 : K) : W → K) =ᵐ[μ]
   S.indicator (fun _ => (1 : K)) := iF
  filter_upwards [hh x (indicatorConstLp 1 h6 h9 (1 : K)), Z, (mY.mpr j).coeFn_toLp] with w a b c
  rw [a,b,c]; by_cases hω : w ∈ S <;> simp [sf,SimpleFunc.piecewise_apply,hω]
 have M := i ((mY.mpr j).toLp sf) (fun _ => ⟨sf,j⟩) tendsto_const_nhds
 rw [G]; change k _ = _; rw [B1 M tendsto_const_nhds]; exact hψ_ind x S h6 h9 j
private lemma a4 {W K : Type*} [MS W] [RK K] {u : Measure W} {S : Set W} (h7 : MT S) (h6 : u S ≠ ⊤)
 :
 ‖indicatorConstLp 1 h7 h6 (1 : K)‖ = (u S).toReal := by
 rw [norm_indicatorConstLp one_ne_zero q9]; simp [measureReal_def]
private lemma a5 {W K E : Type*} [MS W] [RK K] [NG E] [NS K E] [CS E] [DecidableEq E]
 {u : Measure W} (ind1 : Set W → Lp K 1 u)
 (h7 : ∀ {S : Set W} (h9 : MT S) (h8 : u S ≠ ⊤), ind1 S = indicatorConstLp 1 h9 h8 (1 : K))
 (h6 : ∀ {s : SF W E} (_ : Ig s u) {S : Set W} (_ : MT S) {v : E} (_ : v ≠ 0)
  (_ : ∀ w ∈ S, s w = v), u S ≠ ⊤)
 (s : {s : SF W E // Ig s u}) :
 ‖∑ v ∈ s.1.range, if v = 0 then (0 : PT K E (Lp K 1 u)) else PT.tm v (ind1 (s.1 ⁻¹' {v}))‖ ≤
  ‖(mY.mpr s.2).toLp s.1‖ := by
 refine (nS _ _).trans ?_
 rw [a2 s.1 s.2]; refine sL fun v _ => ?_; by_cases hv : v = 0
 · simp [hv]
 · have a := h6 s.2 (s.1.measurableSet_fiber v) hv fun _ h => h
   rw [x6 hv,h7 (s.1.measurableSet_fiber v) a,PT.nt,a4 (s.1.measurableSet_fiber v) a]
private noncomputable def a6 {W : Type*} [MS W]
 (K : Type*) [RK K] (u : Measure W) (S : Set W) : Lp K 1 u :=
 open Classical in
 if h : MT S ∧ u S ≠ ⊤ then indicatorConstLp 1 h.1 h.2 (1 : K) else 0
private lemma a7 {W : Type*} [MS W] (K : Type*) [RK K] (u : Measure W) {A : Finset (Set W)}
 (h9 : ∀ S ∈ A, MT S)
 (h6 : (A : Set (Set W)).PairwiseDisjoint id) {U : Set W}
 (h8 : MT U) (h7 : u U ≠ ⊤) (hU : (⋃ S ∈ A, S) = U) :
 a6 K u U = ∑ S ∈ A, a6 K u S := by
 have c : ∀ {S : Set W} (i : MT S) (a : u S ≠ ⊤),
  a6 K u S = indicatorConstLp 1 i a (1 : K) := fun i a => x7 ⟨i,a⟩
 have a : ∀ S ∈ A, u S ≠ ⊤ := fun S hS => nT h7 (mM (fun _ hω => hU ▸ mem_biUnion hS hω))
 rw [c h8 h7,lE]
 have g : ∀ S ∈ A, ∀ᵐ w ∂u, (a6 K u S : W → K) w = S.indicator (fun _ => (1 : K)) w :=
  fun S hS => by rw [c (h9 S hS) (a S hS)]; exact iF
 have k : ∀ (B : Finset (Set W)), B ⊆ A → ∀ᵐ w ∂u, ((∑ S ∈ B, a6 K u S : Lp K 1 u) : W → K) w =
   ∑ S ∈ B, S.indicator (fun _ => (1 : K)) w := by
  intro B; classical
  refine Finset.induction_on B (fun _ => by
   filter_upwards [lZ K 1 u] with w hω
   rw [sY,sY,hω]; rfl)
   fun S0 B e ih f => ?_
  have o : S0 ∈ A := f (mI S0 B); have m : B ⊆ A := fun S hS => f (mN hS)
  filter_upwards [lB (a6 K u S0) (∑ S ∈ B, a6 K u S), g S0 o, ih m] with w l h0 hB
  rw [sI e,sI e,l,pA,h0,hB]
 have j : (indicatorConstLp 1 h8 h7 (1 : K) : W → K) =ᵐ[u] U.indicator (fun _ => (1 : K)) := iF
 filter_upwards [j, k A Subset.rfl] with w hL hR
 rw [hL,hR]; by_cases hω : w ∈ U
 · obtain ⟨S0,b,d⟩ := mem_iUnion₂.mp (hU.symm ▸ hω)
   rw [iM hω, sE S0 (fun S hS n => F7 (s := S) (dL.mp (h6 b hS n.symm) d) _) (fun h => absurd b h),
    iM (s := S0) d]
 · rw [F7 hω,sZ fun S hS => F7 (fun hm => hω (hU ▸ mem_biUnion hS hm)) _]
private lemma a8 {W : Type*} [MS W] (K : Type*) [RK K] (u : Measure W) (E : Type*) [NG E] [NS K E]
 [CS E]
 (x : E) (S : Set W) (h6 : MT S) (h7 : u S ≠ ⊤) :
 (open Classical in
  let sf := SimpleFunc.piecewise S h6 (SimpleFunc.const W x) (SimpleFunc.const W 0)
  ∑ v ∈ sf.range, if v = 0 then (0 : PT K E (Lp K 1 u)) else PT.tm v (a6 K u (sf ⁻¹' {v}))) =
  PT.tm x (indicatorConstLp 1 h6 h7 (1 : K)) := by
 classical
 let sf := SimpleFunc.piecewise S h6 (SimpleFunc.const W x) (SimpleFunc.const W 0)
 change (∑ v ∈ sf.range, if v = 0 then (0 : PT K E (Lp K 1 u))
  else PT.tm v (a6 K u (sf ⁻¹' {v}))) = _
 have a : ∀ w, sf w = if w ∈ S then x else 0 := fun w => by
  dsimp [sf]; by_cases h : w ∈ S <;> simp [h]
 by_cases hx : x = 0
 · subst hx
   rw [map_zero (PT.tm (𝕜 := K) (E := E) (F := Lp K 1 u)),zero_apply]; exact sZ fun v hv => by
    obtain ⟨w,rfl⟩ := SimpleFunc.mem_range.mp hv; rw [x5 (by rw [a]; split_ifs <;> rfl)]
 · by_cases b : S.Nonempty
   · have d : sf ⁻¹' {x} = S := ext fun w => by
      simp only [mem_preimage,F6,a]; by_cases h : w ∈ S <;> simp [h,Ne.symm hx]
     have c : x ∈ sf.range := by
      obtain ⟨w,hω⟩ := b; exact SimpleFunc.mem_range.mpr ⟨w,by rw [a,x5 hω]⟩
     refine (sE x (fun v hv e => ?_) (fun h => absurd c h)).trans ?_
     · obtain ⟨w,rfl⟩ := SimpleFunc.mem_range.mp hv
       rw [a] at e ⊢; by_cases h : w ∈ S
       · exact absurd (x5 h) e
       · rw [x6 h,x5 rfl]
     · rw [x6 hx,d]; exact x8 _ (x7 ⟨h6,h7⟩)
   · have f : S = ∅ := not_nonempty_iff_eq_empty.mp b
     subst f; have h0 : indicatorConstLp 1 MeasurableSet.empty h7 (1 : K) = 0 := by
      simp [indicatorConstLp_empty]
     rw [h0,map_zero]; exact sZ fun v hv => by
      obtain ⟨w,rfl⟩ := SimpleFunc.mem_range.mp hv; rw [x5 (by rw [a]; simp)]
private lemma a9 {W : Type*} [MS W] (K : Type*) [RK K] (u : Measure W) (E : Type*) [NG E] [NS K E]
 [CS E]
 (h6 : ∀ {s : SF W E} (_ : Ig s u) {S : Set W} (_ : MT S) {v : E} (_ : v ≠ 0)
  (_ : ∀ o ∈ S, s o = v), u S ≠ ⊤)
 {B : E →L[K] Lp K 1 u →L[K] Lp E 1 u}
 (h9 : ∀ (x : E) (g : Lp K 1 u), (B x g : W → E) =ᵐ[u] fun o => (g : W → K) o • x)
 (Φ : PT K E (Lp K 1 u) →L[K] Lp E 1 u)
 (hΦ_tmul : ∀ (x : E) (g : Lp K 1 u), Φ (PT.tm x g) = B x g) :
 ∃ Ψ : Lp E 1 u →L[K] PT K E (Lp K 1 u), (∀ f, ‖Ψ f‖ ≤ ‖f‖) ∧ (∀ f, Φ (Ψ f) = f) ∧
  ∀ (x : E) (S : Set W) (h8 : MT S) (h7 : u S ≠ ⊤), Ψ
   (Φ (PT.tm x (indicatorConstLp 1 h8 h7 (1 : K)))) =
    PT.tm x (indicatorConstLp 1 h8 h7 (1 : K)) := by
 classical
 let ind1 : Set W → Lp K 1 u := a6 K u; have k : ∀ {S : Set W} (h8 : MT S) (h7 : u S ≠ ⊤),
  ind1 S = indicatorConstLp 1 h8 h7 (1 : K) := fun h8 h7 => x7 ⟨h8,h7⟩
 let d : {s : SF W E // Ig s u} → PT K E (Lp K 1 u) := fun s => ∑ v ∈ s.1.range,
   if v = 0 then 0 else PT.tm v (ind1 (s.1 ⁻¹' {v}))
 have l : ∀ {A : Finset (Set W)} (hY : ∀ S ∈ A, MT S) (hG : (A : Set (Set W)).PairwiseDisjoint id)
  {U : Set W}
  (k1 : MT U) (k0 : u U ≠ ⊤) (hU : (⋃ S ∈ A, S) = U),
  ind1 U = ∑ S ∈ A, ind1 S := a7 K u
 have e : ∀ (s : SF W E) (hs : Ig s u) {i : Type _} (B' : Finset i) (P : i → Set W)
  (z : ∀ b ∈ B', MT (P b))
  (r : (B' : Set i).PairwiseDisjoint P) (N : ∀ b ∈ B', ∃ v, ∀ o ∈ P b, s o = v)
  (t : ∀ o, s o ≠ 0 → ∃ b ∈ B', o ∈ P b),
  d ⟨s,hs⟩ = ∑ b ∈ B', if hb : ∃ o ∈ P b, s o ≠ 0 then PT.tm (s hb.choose) (ind1 (P b)) else 0 := by
  intro s hs i B' P z r N t; have G : ∀ v ∈ s.range, v ≠ 0 →
   ind1 (s ⁻¹' {v}) = ∑ b ∈ B', if ∃ o ∈ P b, s o = v then ind1 (P b) else 0 := by
   intro v _ hv; let Bv := B'.filter fun b => ∃ o ∈ P b, s o = v
   have V : InjOn P Bv := fun b₁ h₁ b₂ h₂ hI => by
    by_contra j
    obtain ⟨o,hω,_⟩ := (mH.mp h₁).2; exact dL.mp (r (mH.mp h₁).1 (mH.mp h₂).1 j)
     hω (hI ▸ hω)
   rw [l (A := Bv.image P) (fun S hS => by
     obtain ⟨b,hb,rfl⟩ := mB.mp hS; exact z b (mH.mp hb).1)
    (fun S1 h₁ S2 h₂ j => by
     obtain ⟨b₁,ho,rfl⟩ := mB.mp h₁; obtain ⟨b₂,hO,rfl⟩ := mB.mp h₂
     exact r (mH.mp ho).1 (mH.mp hO).1
      fun h => j (h ▸ rfl))
    (s.measurableSet_fiber v) (h6 hs (s.measurableSet_fiber v) hv fun _ h => h)
    (by ext o; simp only [uM,mB,mH,Bv,mem_preimage,F6]
        refine ⟨?_, fun h => by
         obtain ⟨b,hb,hω⟩ := t o (h ▸ hv); exact ⟨P b, ⟨b, ⟨hb,o,hω,h⟩, rfl⟩, hω⟩⟩
        rintro ⟨_, ⟨b, ⟨hb,ω1,H,h1⟩, rfl⟩, hω⟩; obtain ⟨w,hw⟩ := N b hb
        exact (hw o hω).trans ((hw ω1 H).symm.trans h1)),
    B6 V, I1]
  calc d ⟨s,hs⟩
    = ∑ v ∈ s.range, ∑ b ∈ B', if v ≠ 0 ∧ ∃ o ∈ P b, s o = v then PT.tm v (ind1 (P b)) else 0 :=
        sC rfl fun v T => by
         by_cases hv : v = 0
         · simp [hv]
         · rw [x6 hv,G v T hv,E1]
           exact sC rfl fun b _ => by
            by_cases h : ∃ o ∈ P b, s o = v <;> simp [hv,h]
    _ = ∑ b ∈ B', ∑ v ∈ s.range, _ := B8
    _ = _ := sC rfl fun b hb => by
        by_cases h : ∃ o ∈ P b, s o ≠ 0
        · rw [x7 h, sE (s h.choose) (fun v _ j => x6 fun ⟨_,ω1,H,h1⟩ => j <| by
            obtain ⟨w,hw⟩ := N b hb
            exact h1.symm.trans ((hw ω1 H).trans (hw h.choose h.choose_spec.1).symm))
           (fun hm => absurd (s.mem_range_self h.choose) hm),
           x5 ⟨h.choose_spec.2,h.choose,h.choose_spec.1,rfl⟩]
        · rw [dif_neg h]
          exact sZ fun v _ => x6 fun ⟨hv,o,hω,h1⟩ => h ⟨o,hω,h1.symm ▸ hv⟩
 clear l; have J : ∀ s1 s2 : {s : SF W E // Ig s u},
  d ⟨s1.1 + s2.1,s1.2.add s2.2⟩ = d s1 + d s2 := fun s1 s2 => by
  let B' := s1.1.range ×ˢ s2.1.range
  let P : E × E → Set W := fun p => s1.1 ⁻¹' {p.1} ∩ s2.1 ⁻¹' {p.2}
  have z : ∀ p ∈ B', MT (P p) := fun p _ => (s1.1.measurableSet_fiber p.1).inter
   (s2.1.measurableSet_fiber p.2)
  have r : (B' : Set (E × E)).PairwiseDisjoint P := fun p1 _ p2 _ j => dL.mpr
   fun _ h₁ h₂ => j (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2))
  have t : ∀ o, ∃ p ∈ B', o ∈ P p := fun o =>
   ⟨(s1.1 o, s2.1 o), Finset.mem_product.mpr ⟨s1.1.mem_range_self o,s2.1.mem_range_self o⟩, rfl,
    rfl⟩
  rw [e (s1.1 + s2.1) (s1.2.add s2.2) B' P z r
   (fun (p : E × E) _ => ⟨p.1 + p.2, fun _ (h : s1.1 _ = p.1 ∧ s2.1 _ = p.2) => congrArg₂ (· + ·)
    h.1 h.2⟩) (fun o _ => t o),
   e s1.1 s1.2 B' P z r (fun (p : E × E) _ => ⟨p.1,fun _ (h : s1.1 _ = p.1 ∧ s2.1 _ = p.2) => h.1⟩)
    (fun o _ => t o),
   e s2.1 s2.2 B' P z r (fun (p : E × E) _ => ⟨p.2,fun _ (h : s1.1 _ = p.1 ∧ s2.1 _ = p.2) => h.2⟩)
    (fun o _ => t o),
   ← sA]
  refine sC rfl fun p _ => ?_
  have n : ∀ (s : SF W E) (v : E), (∀ o ∈ P p, s o = v) → (if h : ∃ o ∈ P p, s o ≠ 0 then PT.tm
    (𝕜 := K) (s h.choose) (ind1 (P p)) else 0) =
    if (P p).Nonempty then PT.tm (𝕜 := K) v (ind1 (P p)) else 0 := by
   intro s v hv; by_cases j : (P p).Nonempty
   · rw [x5 j]
     by_cases Y : v = 0
     · subst Y; rw [map_zero (PT.tm (𝕜 := K) (E := E) (F := Lp K 1 u)), zero_apply, dif_neg
        fun ⟨o,hω,h⟩ => h (hv o hω)]
     · obtain ⟨ω0,m⟩ := j
       have q : ∃ o ∈ P p, s o ≠ 0 := ⟨ω0,m,(hv ω0 m).symm ▸ Y⟩
       rw [x7 q,hv q.choose q.choose_spec.1]
   · rw [x6 j,dif_neg fun ⟨o,hω,_⟩ => j ⟨o,hω⟩]
  have hW := n (s1.1 + s2.1) (p.1 + p.2) fun _ h => congrArg₂ (· + ·) h.1 h.2
  have h1 := n s1.1 p.1 fun _ h => h.1; have h2 := n s2.1 p.2 fun _ h => h.2
  refine hW.trans (Eq.trans ?_ (congrArg₂ (· + ·) h1.symm h2.symm))
  have hh : ∀ x y : E, PT.tm (𝕜 := K) (x + y) (ind1 (P p)) = PT.tm (𝕜 := K) x (ind1 (P p)) +
    PT.tm (𝕜 := K) y (ind1 (P p)) := fun x y => by
   rw [map_add (PT.tm (𝕜 := K) (E := E) (F := Lp K 1 u)),add_apply]
  by_cases M : (P p).Nonempty
  · simp only [M,↓reduceIte,hh]
  · simp only [M,↓reduceIte,u0]
 have C : ∀ (c : K) (s : {s : SF W E // Ig s u}), d ⟨c • s.1,s.2.smul c⟩ = c • d s := fun c s => by
  rw [e (c • s.1) (s.2.smul c) s.1.range (fun v : E => s.1 ⁻¹' ({v} : Set E))
   (fun v _ => s.1.measurableSet_fiber v)
   (fun v₁ _ v₂ _ j => dL.mpr fun _ (h₁ : s.1 _ = v₁) (h₂ : s.1 _ = v₂) => j (h₁.symm.trans h₂))
   (fun v _ => ⟨c • v,fun _ (h : s.1 _ = v) => x8 (c • ·) h⟩)
   (fun o _ => ⟨s.1 o,s.1.mem_range_self o,F6.mpr rfl⟩),
   sD]
  refine sC rfl fun v _ => ?_
  by_cases hc : c = 0
  · subst hc
    have O : ¬ ∃ o ∈ s.1 ⁻¹' {v}, ((0 : K) • s.1) o ≠ 0 := fun ⟨o,_,h⟩ => h (zero_smul K (s.1 o))
    rw [zero_smul K (if v = 0 then (0 : PT K E (Lp K 1 u))
     else PT.tm v (ind1 (s.1 ⁻¹' {v}))), dif_neg O]
  · by_cases hv : v = 0
    · subst hv
      have hD : ¬ ∃ o ∈ s.1 ⁻¹' ({0} : Set E), (c • s.1) o ≠ 0 := fun ⟨o,hω,h⟩ =>
       h (by change c • s.1 o = 0; rw [F6.mp hω,smul_zero])
      rw [dif_neg hD,x5 rfl,smul_zero]
    · by_cases j : (s.1 ⁻¹' {v}).Nonempty
      · obtain ⟨ω0,m⟩ := j
        have q : ∃ o ∈ s.1 ⁻¹' {v}, (c • s.1) o ≠ 0 := ⟨ω0,m,smul_ne_zero hc ((F6.mp m).symm ▸ hv)⟩
        have X : (c • s.1) q.choose = c • v := x8 (c • ·) (F6.mp q.choose_spec.1)
        have Z : PT.tm (𝕜 := K) (c • v) (ind1 (s.1 ⁻¹' {v})) =
         c • PT.tm (𝕜 := K) v (ind1 (s.1 ⁻¹' {v})) := by
         rw [map_smul (PT.tm (𝕜 := K) (E := E) (F := Lp K 1 u)),smul_apply]
        refine (x7 q).trans ?_
        rw [x6 hv,X]; exact Z
      · have h0 : ind1 (s.1 ⁻¹' {v}) = 0 := by
         rw [not_nonempty_iff_eq_empty.mp j,k MeasurableSet.empty (by simp),lE]
         have Q : (indicatorConstLp 1 MeasurableSet.empty (by simp) (1 : K) : W → K) =ᵐ[u]
          (∅ : Set W).indicator (fun _ => (1 : K)) := iF
         filter_upwards [Q, lZ K 1 u] with _ a b
         rw [a,b]; simp
        rw [dif_neg fun ⟨o,hω,_⟩ => j ⟨o,hω⟩,x6 hv,h0,map_zero,smul_zero]
 clear e; have D : ∀ s : {s : SF W E // Ig s u}, ‖d s‖ ≤ ‖(mY.mpr s.2).toLp s.1‖ := a5 ind1 @k h6
 exact @a3 W _ K _ u E _ _ _ h6 _ h9 Φ hΦ_tmul ind1 @k d
  _ (fun _ => rfl) (fun x S h8 h7 _ => a8 K u E x S h8 h7)
  J C D
private lemma ba {W : Type*} [MS W] (K : Type*) [RK K] (m : Measure W) (E : Type*) [NG E] [NS K E]
 [CS E]
 (Φ : PT K E (Lp K 1 m) →L[K] Lp E 1 m)
 (Ψ : Lp E 1 m →L[K] PT K E (Lp K 1 m))
 (hΨ_ind : ∀ (x : E) (S : Set W) (h7 : MT S) (h6 : m S ≠ ⊤), Ψ
  (Φ (PT.tm x (indicatorConstLp 1 h7 h6 (1 : K)))) = PT.tm x (indicatorConstLp 1 h7 h6 (1 : K)))
 (u : PT K E (Lp K 1 m)) : Ψ (Φ u) = u := by
 suffices e : Ψ.comp Φ = ContinuousLinearMap.id K _ from congrFun (x8 DFunLike.coe e) u
 refine PT.et fun x g => ?_
 let L1 : Lp K 1 m →L[K] PT K E (Lp K 1 m) := Ψ.comp (Φ.comp (PT.tm x))
 let L2 : Lp K 1 m →L[K] PT K E (Lp K 1 m) := PT.tm x
 suffices hL : L1 = L2 from congrFun (x8 DFunLike.coe hL) g
 refine ContinuousLinearMap.ext fun h => ?_
 refine Lp.induction (α := W) (E := K) (p := 1) (μ := m) q9
  (motive := fun h => L1 h = L2 h)
  (fun c S h7 h6 => ?_)
  (fun f1 f2 j i _ h₁ h₂ => by rw [map_add,map_add,h₁,h₂])
  (isClosed_eq L1.continuous L2.continuous) h
 have hc : indicatorConstLp 1 h7 h6.ne c = c • indicatorConstLp 1 h7 h6.ne (1 : K) := by
  rw [lE]; have h1 : (indicatorConstLp 1 h7 h6.ne (1 : K) : W → K) =ᵐ[m]
   S.indicator (fun _ => (1 : K)) := iF
  have f : (indicatorConstLp 1 h7 h6.ne c : W → K) =ᵐ[m] S.indicator (fun _ => c) := iF
  filter_upwards [f, lS c (indicatorConstLp 1 h7 h6.ne (1 : K)), h1] with w a b d
  rw [a,b,pS,d]; by_cases hω : w ∈ S <;> simp [hω]
 change L1 (indicatorConstLp 1 h7 h6.ne c) = L2 (indicatorConstLp 1 h7 h6.ne c)
 rw [hc,map_smul,map_smul]; exact x8 (c • ·) (hΨ_ind x S h7 h6.ne)
private noncomputable def bb {W : Type*} [MS W] (K : Type*) [RK K] (m : Measure W) (E : Type*)
 [NG E] [NS K E] [CS E] :
 PT K E (Lp K 1 m) ≃ₗᵢ[K] Lp E 1 m := by
 classical
 have b : ∀ {s : SF W E} (hs : Ig s m) {S : Set W} (l : MT S) {v : E} (hv : v ≠ 0)
  (d : ∀ w ∈ S, s w = v),
  m S ≠ ⊤ := by
  intro s hs S l v hv d; have j := (hs.indicator l).2
  rw [fB] at j; have q : ‖v‖ₑ * m S < ⊤ := lt_of_eq_of_lt (by
   rw [← lK,← lI l]; refine lC fun w => ?_; by_cases hω : w ∈ S
   · simp [Set.indicator_of_mem hω,d w hω]
   · simp [Set.indicator_of_notMem hω]) j
  intro p; rw [p,G4 (enorm_ne_zero.mpr hv)] at q; exact lt_irrefl ⊤ q
 have a : ∀ (x : E) (g : Lp K 1 m), MemLp (fun w => (g : W → K) w • x) 1 m := fun x g => mY.mpr
  ((mY.mp (lP g)).smul_const x)
 set B : E →L[K] Lp K 1 m →L[K] Lp E 1 m := LinearMap.mkContinuous₂
   (LinearMap.mk₂ K (fun x g => (a x g).toLp (fun w => (g : W → K) w • x)) (fun x₁ x₂ g => by
     rw [lE]; filter_upwards [(a (x₁ + x₂) g).coeFn_toLp, lB ((a x₁ g).toLp _) ((a x₂ g).toLp _),
      (a x₁ g).coeFn_toLp, (a x₂ g).coeFn_toLp] with w h1 h2 h3 h4
     rw [h1,h2,pA,h3,h4,smul_add])
    (fun c x g => by
     rw [lE]; filter_upwards [(a (c • x) g).coeFn_toLp, lS c ((a x g).toLp _),
      (a x g).coeFn_toLp] with w h1 h2 h3
     rw [h1,h2,pS,h3,smul_comm])
    (fun x g1 g2 => by
     rw [lE]; filter_upwards [(a x (g1 + g2)).coeFn_toLp, lB g1 g2, lB ((a x g1).toLp _)
      ((a x g2).toLp _),
      (a x g1).coeFn_toLp, (a x g2).coeFn_toLp] with w h1 hg h2 h3 h4
     rw [h1,hg,pA,add_smul,h2,pA,h3,h4])
    (fun c x g => by
     rw [lE]; filter_upwards [(a x (c • g)).coeFn_toLp, lS c g, lS c ((a x g).toLp _),
      (a x g).coeFn_toLp] with w h1 hg h2 h3
     rw [h1,hg,pS,qM,mul_smul,h2,pS,h3]))
   1 (fun x g => by
    dsimp
    rw [u1,lT,lD,F3,F3]
    have k : (∫⁻ w, ‖(g : W → K) w • x‖ₑ ∂m) = ‖x‖ₑ * ∫⁻ w, ‖(g : W → K) w‖ₑ ∂m := by
     rw [← q4 _ _ enorm_ne_top]; exact lC fun w => by simp [enorm_smul,mul_comm]
    rw [k,tU,toReal_enorm,u5])
 set Φ := PT.lf B; have o : ‖Φ‖ ≤ 1 := (PT.nl B).trans (H2 _ z0 _)
 have i := a9 K m E b (fun x g => (a x g).coeFn_toLp) Φ (PT.lt B)
 let Ψ := i.choose; have r := i.choose_spec.1
 have n := i.choose_spec.2.1; have e := i.choose_spec.2.2
 have f : ∀ u, Ψ (Φ u) = u := ba K m E Φ Ψ e; exact
  { toFun := Φ
    map_add' := Φ.map_add
    map_smul' := Φ.map_smul
    invFun := Ψ
    left_inv := f
    right_inv := n
    norm_map' := fun u => v8 (by simpa using (Φ.le_opNorm u).trans (gR o (nN u)))
     (by have h := r (Φ u); rwa [f u] at h) }
private lemma bc {W : Type*} [MS W] (K : Type*) [RK K] (u : Measure W) (E : Type*) [NG E] [NS K E]
 [CS E]
 (x : E) (g : Lp K 1 u) :
 (bb K u E (PT.tm x g) : W → E) =ᵐ[u] fun w => (g : W → K) w • x := by
 have a : bb K u E (PT.tm x g) = (mY.mpr ((mY.mp (lP g)).smul_const x)).toLp
   (fun w => (g : W → K) w • x) := PT.lt _ x g
 rw [a]; exact MemLp.coeFn_toLp _
private lemma bd (Q : Type*) [RK Q] (B F : Type*) [NG B] [NS Q B] [CS B] [NG F] [NS Q F] [FD Q F] :
 ∃ (L : ℕ) (y : Fin L → F), (∀ l, ‖y l‖ = 1) ∧ ∀ u : PT Q B F, ∃ f : Fin L → B, u = ∑ l, PT.tm (f l)
   (y l) ∧
   ∑ l, ‖f l‖ ≤ 2 * ‖u‖ := by
 have A : ∀ u : PT Q B F, ∃ v : TP Q B F, u = ((⟨v⟩ : PA Q B F) : PT Q B F) := by
  set d := Module.finrank Q F; set bF : Module.Basis (Fin d) Q F := Module.finBasis Q F
  set coordCLM : Fin d → (F →L[Q] Q) := fun i => (bF.coord i).toContinuousLinearMap
  set slice : Fin d → (PT Q B F →L[Q] B) := fun i => PT.lf <| LinearMap.mkContinuous₂
    (LinearMap.mk₂ Q (fun x w => coordCLM i w • x) (fun x₁ x₂ w => by simp [smul_add])
     (fun c x w => smul_comm (coordCLM i w) c x)
     (fun x w1 w2 => by simp [add_smul])
     (fun c x w => by simp [mul_smul]))
    ‖coordCLM i‖ (fun x w => by
     dsimp
     rw [y3,u5 ‖coordCLM i w‖,u4]; exact (gL ((coordCLM i).le_opNorm w) (nN x)).trans_eq (by ring))
  have hI : (∑ i : Fin d, ((PT.tm (𝕜 := Q)).flip (bF i)).comp (slice i)) =
   ContinuousLinearMap.id Q (PT Q B F) := by
   refine PT.et fun x w => ?_
   simp only [sum_apply,C0,Gw,slice,PT.lt,D2]
   change (∑ i : Fin d, PT.tm (bF.coord i w • x) (bF i)) = PT.tm x w
   conv_rhs => rw [← bF.sum_repr w]
   rw [E1]; refine sC rfl fun i _ => ?_; simp [Module.Basis.coord_apply,map_smul]
  intro u; refine ⟨∑ i : Fin d,slice i u ⊗ₜ[Q] bF i,?_⟩
  have hu := (congrFun (x8 DFunLike.coe hI) u).symm; refine hu.trans ?_
  simp only [sum_apply,C0,Gw,PT.tmul_def]
  have H : ∀ S : Finset (Fin d), (∑ i ∈ S, ((⟨slice i u ⊗ₜ[Q] bF i⟩ : PA Q B F) : PT Q B F)) =
   ((⟨∑ i ∈ S,slice i u ⊗ₜ[Q] bF i⟩ : PA Q B F) : PT Q B F) := by
   intro S
   classical
   refine Finset.induction_on S (by rfl) fun i S hi ih => ?_
   rw [sI hi,sI hi,ih,← C2]; rfl
  exact H Finset.univ
 by_cases N : Subsingleton F
 · have : Subsingleton F := N
   refine ⟨0, Fin.elim0, fun l => Fin.elim0 l, fun u => ⟨Fin.elim0,?_,by simp⟩⟩
   obtain ⟨v,rfl⟩ := A u; have hY : v = 0 := TensorProduct.induction_on v rfl
    (fun x w => by rw [Subsingleton.elim w 0,TensorProduct.tmul_zero])
    (fun _ _ h₁ h₂ => by rw [h₁,h₂,u0])
   subst hY; simp; rfl
 · have : Nontrivial F := not_subsingleton_iff_nontrivial.mp N
   let _ := NormedSpace.restrictScalars R Q F; have : FD R F := FiniteDimensional.trans R Q F
   have : ProperSpace F := FiniteDimensional.proper R F
   classical
   have U : IsCompact (Metric.sphere (0 : F) 1) := isCompact_sphere (0 : F) 1
   obtain ⟨tNet,W⟩ := U.elim_finite_subcover
    (fun y : Metric.sphere (0 : F) 1 => Metric.ball y.1 (1 / 3 : R))
    (fun _ => Metric.isOpen_ball)
    (fun y hy => uM.mpr ⟨⟨y,hy⟩, Metric.mem_ball_self (by norm_num)⟩)
   set net : Set F := (tNet.image Subtype.val : Set F)
   have b : net.Finite := (tNet.image Subtype.val).finite_toSet
   have q : net ⊆ Metric.sphere (0 : F) 1 := fun y hy => by obtain ⟨z,_,rfl⟩ := mB.mp hy; exact z.2
   have s : Metric.sphere (0 : F) 1 ⊆ ⋃ y ∈ net, Metric.ball y (1 / 3 : R) := fun y hy => by
    obtain ⟨z,hz⟩ := uM.mp (W hy); obtain ⟨h6,ho⟩ := uM.mp hz
    exact mem_iUnion₂.mpr ⟨z.1,mE _ h6,ho⟩
   set L := b.toFinset.card; set eNet : Fin L ≃ {y : F // y ∈ b.toFinset} :=
    (Fintype.equivFinOfCardEq (by simp [L])).symm
   set y : Fin L → F := fun l => (eNet l).1; have C : ∀ l, ‖y l‖ = 1 := fun l =>
    mem_sphere_zero_iff_norm.mp (q (b.mem_toFinset.mp (eNet l).2))
   have n : ∀ w : F, ‖w‖ = 1 → ∃ l : Fin L, ‖w - y l‖ ≤ 1 / 3 := by
    intro w hw; have P := s (mem_sphere_zero_iff_norm.mpr hw)
    rw [mem_iUnion₂] at P; obtain ⟨z,hz,hO⟩ := P; refine ⟨eNet.symm ⟨z,b.mem_toFinset.mpr hz⟩, ?_⟩
    simpa [y,dist_eq_norm] using (Metric.mem_ball.mp hO).le
   have E : ∀ w : F, ∃ c : Fin L → R,
    w = ∑ l, (c l : Q) • y l ∧ ∑ l, |c l| ≤ (3 / 2 : R) * ‖w‖ := by
    intro w; have X : ∀ v : F, ∃ (r : R) (l : Fin L),
     r = ‖v‖ ∧ ‖v - (r : Q) • y l‖ ≤ (1 / 3 : R) * ‖v‖ := by
     intro v; by_cases hv : v = 0
     · obtain ⟨w0,hD⟩ := exists_ne (0 : F)
       obtain ⟨l0,_⟩ := n ((‖w0‖ : Q)⁻¹ • w0) (by
        rw [y3,norm_inv,rO,abs_norm,H7 (norm_ne_zero_iff.mpr hD)])
       subst hv; exact ⟨0,l0,by simp,by simp⟩
     · have D : 0 < ‖v‖ := E5.mpr hv
       set v₁ : F := (‖v‖ : Q)⁻¹ • v; have hW : ‖v₁‖ = 1 := by
        rw [y3,norm_inv,rO,abs_norm,H7 D.ne']
       obtain ⟨l,hl⟩ := n v₁ hW; refine ⟨‖v‖,l,rfl,?_⟩
       have hG : v - (‖v‖ : Q) • y l = (‖v‖ : Q) • (v₁ - y l) := by
        simp only [v₁,smul_sub,smul_smul]; rw [mul_inv_cancel₀ (by exact_mod_cast D.ne'),one_smul]
       rw [hG,y3,rO,abs_norm,u5]; exact gR hl D.le
    choose rFn lFn O M using X
    let rem : ℕ → F := fun k => Nat.rec w (fun _ v => v - (rFn v : Q) • y (lFn v)) k
    have h : ∀ k : ℕ, ‖rem k‖ ≤ (1 / 3 : R) ^ k * ‖w‖ := by
     intro k; induction k with
     | zero => simp [rem]
     | succ k ih =>
      calc ‖rem (k + 1)‖ ≤ (1 / 3 : R) * ‖rem k‖ := M (rem k)
        _ ≤ (1 / 3 : R) * ((1 / 3 : R) ^ k * ‖w‖) := gL ih (by norm_num)
        _ = (1 / 3 : R) ^ (k + 1) * ‖w‖ := by ring
    have G : Sm fun k : ℕ => (1 / 3 : R) ^ k * ‖w‖ :=
     (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖w‖
    have j : Sm fun k : ℕ => |rFn (rem k)| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun k => by rw [O,abs_norm]; exact h k) G
    set c : Fin L → R := fun l => ∑' k : ℕ, if lFn (rem k) = l then rFn (rem k) else 0
    have o : ∀ l, Sm fun k : ℕ => if lFn (rem k) = l then rFn (rem k) else 0 :=
     fun l => Summable.of_norm_bounded j fun k => by split_ifs <;> simp
    refine ⟨c,?_,?_⟩
    · have h8 : ∀ K : ℕ, w - ∑ k ∈ Finset.range K, (rFn (rem k) : Q) • y (lFn (rem k)) = rem K := by
       intro K; induction K with
       | zero => simp [rem]
       | succ k ih =>
        rw [sR,sub_add_eq_sub_sub,ih]
      have m : Tendsto (fun K : ℕ =>
       ∑ k ∈ Finset.range K, (rFn (rem k) : Q) • y (lFn (rem k))) atTop (𝓝 w) := by
       rw [tP]; intro e hε; have h0 : Tendsto (fun K : ℕ => (1 / 3 : R) ^ K * ‖w‖) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
         (by norm_num : (0 : R) ≤ 1 / 3) (by norm_num)).mul_const ‖w‖
       obtain ⟨K0,k0⟩ := (tP.mp h0) e hε; refine ⟨K0,fun K hK => ?_⟩
       rw [y5,y4,h8 K]; refine (h K).trans_lt ?_
       simpa [Real.dist_eq,abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg w))] using k0 K hK
      have p : Tendsto (fun K : ℕ => ∑ l : Fin L, ((∑ k ∈ Finset.range K,
        if lFn (rem k) = l then rFn (rem k) else 0 : R) : Q) • y l) atTop
       (𝓝 (∑ l : Fin L, (c l : Q) • y l)) :=
       B2 Finset.univ fun l _ => ((RCLike.continuous_ofReal.tendsto (c l)).comp
         (o l).hasSum.tendsto_sum_nat).smul_const (y l)
      have V : ∀ K : ℕ, (∑ k ∈ Finset.range K, (rFn (rem k) : Q) • y (lFn (rem k))) = ∑ l : Fin L,
       ((∑ k ∈ Finset.range K, if lFn (rem k) = l then rFn (rem k) else 0 : R) : Q) • y l := by
       intro K; trans ∑ l : Fin L, ∑ k ∈ Finset.range K,
        (if lFn (rem k) = l then (rFn (rem k) : Q) • y l else 0)
       · rw [B8]
         exact sC rfl fun k _ => by simp
       · refine sC rfl fun l _ => ?_
         have Y : ∀ S : Finset ℕ, ∀ f : ℕ → R,
          ((∑ k ∈ S, f k : R) : Q) = ∑ k ∈ S, (f k : Q) := fun S f => by
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih => simp [Finset.sum_insert ha,ih]
         rw [Y,Finset.sum_smul]; exact sC rfl fun k _ => by split_ifs <;> simp
      simp_rw [← V] at p; exact B1 m p
    · have t : ∀ l, |c l| ≤ ∑' k : ℕ, if lFn (rem k) = l then |rFn (rem k)| else 0 := fun l => by
        have h1 : Sm fun k : ℕ => if lFn (rem k) = l then |rFn (rem k)| else 0 :=
         Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun k => by split_ifs <;> simp [abs_nonneg]) j
        simpa using (H8 (o l).norm).trans_eq
         (tsum_congr fun k => by split_ifs <;> simp)
      have h1 : ∀ l, Sm fun k : ℕ => if lFn (rem k) = l then |rFn (rem k)| else 0 :=
       fun l => Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> simp [abs_nonneg]) j
      calc (∑ l : Fin L, |c l|)
        ≤ ∑ l : Fin L, ∑' k : ℕ, if lFn (rem k) = l then |rFn (rem k)| else 0 := sL fun l _ => t l
        _ = ∑' k : ℕ, ∑ l : Fin L, if lFn (rem k) = l then |rFn (rem k)| else 0 :=
            (Summable.tsum_finsetSum fun l _ => h1 l).symm
        _ = ∑' k : ℕ, |rFn (rem k)| := tsum_congr fun k => by simp
        _ ≤ ∑' k : ℕ, (1 / 3 : R) ^ k * ‖w‖ :=
            G9 (fun k => by rw [O,abs_norm]; exact h k)
             j G
        _ = (3 / 2 : R) * ‖w‖ := by
            rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            ring
   refine ⟨L,y,C,fun u => ?_⟩
   by_cases h7 : u = 0
   · subst h7; exact ⟨0,by simp,by simp⟩
   · have J : 0 < ‖u‖ := E5.mpr h7
     obtain ⟨v,rfl⟩ := A u; have D : ‖((⟨v⟩ : PA Q B F) : PT Q B F)‖ = aD Q v := by
      rw [C4,PA.norm_def]
     rw [D] at J ⊢; obtain ⟨r,hr,hh⟩ := exists_lt_of_csInf_lt (aE Q v)
      (show aD Q v < (4 / 3 : R) * aD Q v by linarith)
     obtain ⟨K,g,w,rfl,rfl⟩ := pM.mp hr; choose c T Z using fun a : Fin K => E (w a)
     set f : Fin L → B := fun l => ∑ a : Fin K, (c a l : Q) • g a; refine ⟨f,?_,?_⟩
     · have h9 : (∑ a : Fin K, g a ⊗ₜ[Q] w a) = ∑ l : Fin L, f l ⊗ₜ[Q] y l := by
        calc (∑ a : Fin K, g a ⊗ₜ[Q] w a)
          = ∑ a : Fin K, ∑ l : Fin L, ((c a l : Q) • g a) ⊗ₜ[Q] y l := sC rfl fun a _ => by
               conv_lhs => rw [T a]
               rw [TensorProduct.tmul_sum]; exact sC rfl fun l _ =>
                (TensorProduct.tmul_smul _ _ _).trans (TensorProduct.smul_tmul' _ _ _).symm
          _ = ∑ l : Fin L, ∑ a : Fin K, ((c a l : Q) • g a) ⊗ₜ[Q] y l := B8
          _ = ∑ l : Fin L, f l ⊗ₜ[Q] y l := sC rfl fun l _ =>
               (E1 ((TensorProduct.mk Q B F).flip (y l)) _ _).symm
       rw [h9]; have H : ∀ S : Finset (Fin L),
        ((⟨∑ l ∈ S,f l ⊗ₜ[Q] y l⟩ : PA Q B F) : PT Q B F) = ∑ l ∈ S, PT.tm (f l) (y l) := by
        intro S
        classical
        refine Finset.induction_on S (by rfl) fun l S hl ih => ?_
        rw [sI hl,sI hl,← ih,PT.tmul_def,← C2]; rfl
       exact H Finset.univ
     · calc (∑ l : Fin L, ‖f l‖) ≤ ∑ l : Fin L, ∑ a : Fin K, |c a l| * ‖g a‖ :=
             sL fun l _ => (nS _ _).trans (sL fun a _ => by
               rw [y3,rO])
         _ = ∑ a : Fin K, ‖g a‖ * (∑ l : Fin L, |c a l|) := by
             rw [B8]; exact sC rfl fun a _ => by
              rw [sM]; exact sC rfl fun l _ => u5 _ _
         _ ≤ ∑ a : Fin K, ‖g a‖ * ((3 / 2 : R) * ‖w a‖) := sL fun a _ => gL (Z a) (nN _)
         _ = (3 / 2 : R) * ∑ a : Fin K, ‖g a‖ * ‖w a‖ := by
             rw [sM]; exact sC rfl fun a _ => by ring
         _ ≤ (3 / 2 : R) * ((4 / 3 : R) * aD Q (∑ a, g a ⊗ₜ[Q] w a)) := gL hh.le (by norm_num)
         _ = 2 * aD Q (∑ a, g a ⊗ₜ[Q] w a) := by ring
end ProjectiveTensorConstruction
private abbrev be (K : Type*) [RK K] (p : R) := LS K (Measure.count : Measure ℕ) p
private abbrev bf (K : Type*) [RK K] (p : R) := LS K uI p
section AnalyticCore
private lemma bg {Y : Type*} [MS Y] [MeasurableSingletonClass Y]
 {P : Y → Prop} (h : ∀ᵐ n ∂(Measure.count : Measure Y), P n) : ∀ n, P n := by
 rw [ae_iff,Measure.count_eq_zero_iff] at h
 exact fun n => not_not.mp fun hn => H3.mp h n hn
private lemma bh {p d : R} (hp : 0 < p) (hδ : 0 < d) :
 (∫⁻ t in Ioo (0 : R) d, ofReal (t ^ (1 / p - 1))) = ofReal (p * d ^ (1 / p)) := by
 have h := aq (oD.mpr hp) (ofReal d); rw [v3, inv_inv, ← v3, oW hδ.le (oD.mpr hp).le, ← oM hp.le,
  ← lI mG] at h
 rw [← h,← lI mO]; refine lC fun t => ?_; by_cases ht : 0 < t
 · simp only [iM (mem_Ioi.mpr ht),oJ hδ]
   by_cases a : t < d
   · rw [x5 a,iM (mem_Ioo.mpr ⟨ht,a⟩)]
   · rw [x6 a,F7 fun hm => a hm.2]
 · simp [Ga (show t ∉ Ioo (0 : R) d from fun hm => ht hm.1),
    Ga (show t ∉ Ioi (0 : R) from ht)]
private lemma bi {X K : Type*} [MS X] [NG K] [MS K] [OpensMeasurableSpace K] (u : Measure X)
 [SFinite u] {g : X → K} (hg : AEMeasurable g u) :
 (∫⁻ x, (‖g x‖₊ : R8) ∂u) = eN u 1 1 g := by
 set gm := hg.mk g
 have c : Mb fun x => (‖gm x‖₊ : R8) := hg.measurable_mk.nnnorm.coe_nnreal_ennreal
 have d : (∫⁻ x, (‖g x‖₊ : R8) ∂u) = ∫⁻ x, (‖gm x‖₊ : R8) ∂u :=
  lH (hg.ae_eq_mk.mono fun x hx => by simp [gm,hx])
 rw [d,ak 1 1 hg.ae_eq_mk,ar u z1]
 simp only [o1,v3,inv_one,ENNReal.rpow_one,u1]; have b : ∀ x, (‖gm x‖₊ : R8) =
  ∫⁻ s in Ioi (0 : R), if ofReal s < (‖gm x‖₊ : R8) then 1 else 0 := fun x => by
  simpa [Real.rpow_zero] using (aq z1 (‖gm x‖₊ : R8)).symm
 conv_lhs => arg 2; ext x; rw [b x]
 rw [q3 (Measurable.ite (mV (m2.ennreal_ofReal) (c.comp m1)) mK mK).aemeasurable]
 refine lG mG fun s _ => ?_
 rw [← lintegral_indicator_one (mV mK c)]; exact lC fun x => by
  by_cases h : ofReal s < (‖gm x‖₊ : R8)
  · rw [x5 h,iM (s := {a | ofReal s < (‖gm a‖₊ : R8)}) (pM.mpr h),Pi.one_apply]
  · rw [x6 h,F7 (s := {a | ofReal s < (‖gm a‖₊ : R8)}) fun hm => h (pM.mp hm)]
private lemma bj {X K : Type*} [MS X] [NG K] (u : Measure X) {p : R} (hp : 0 < p) (g : X → K)
 {d : R} (hδ : 0 < d) :
 ofReal (p * d ^ (1 / p)) * dR u g d ≤ eN u p 1 g := by
 rw [← bh hp hδ, ← lintegral_mul_const (f := fun t : R => ofReal (t ^ (1 / p - 1))) _
   ((E7.pow_const _).ennreal_ofReal),
  aj]
 exact (q2 mO fun t ht => F5 (aa u g ht.2.le) _).trans
  (q1 A9)
private lemma bk {X K : Type*} [MS X] [NG K] (u : Measure X) (g : X → K) {t : R} (ht : 0 < t) :
 u {x : X | dR u g t < (‖g x‖₊ : R8)} ≤ ENNReal.ofReal t := by
 have _ := ht; set r := dR u g t; by_cases a : r = ⊤
 · simp [a]
 have b : {x : X | r < (‖g x‖₊ : R8)} =
  ⋃ n : ℕ, {x : X | r + ofReal (((n : R) + 1)⁻¹) < (‖g x‖₊ : R8)} := by
  ext x; simp only [pM,uM]
  refine ⟨fun hx => ?_, fun ⟨_,hn⟩ => (A6 bot_le).trans_lt hn⟩
  have c : (‖g x‖₊ : R8) - r ≠ ⊤ := ENNReal.sub_ne_top G1
  have d : 0 < ((‖g x‖₊ : R8) - r).toReal := j4 (tsub_pos_of_lt hx).ne' c; obtain ⟨n,hn⟩ := q8 d
  have h : ofReal (((n : R) + 1)⁻¹) < (‖g x‖₊ : R8) - r := by
   rw [← oT c]; exact (oJ d).mpr (by simpa [one_div] using hn)
  refine ⟨n,?_⟩
  calc r + ofReal (((n : R) + 1)⁻¹)
    < r + ((‖g x‖₊ : R8) - r) := ENNReal.add_lt_add_left a h
    _ = (‖g x‖₊ : R8) := add_tsub_cancel_of_le hx.le
 have e : Monotone fun n : ℕ =>
  {x : X | r + ofReal (((n : R) + 1)⁻¹) < (‖g x‖₊ : R8)} := fun _ _ k _ hx =>
  pM.mpr (lX (u8 (oL (inv_anti₀ (by positivity) (by gcongr))) r)
   (pM.mp hx))
 rw [b,e.measure_iUnion]; refine iSup_le fun n => E4.mp fun f => ?_
 have i : r < r + ofReal (((n : R) + 1)⁻¹) := ENNReal.lt_add_right a (oP.mpr (by positivity)).ne'
 exact not_le.mpr i (le_sInf fun s hs => E4.mp fun j => not_le.mpr f
  ((mM fun x (hx : _ < (‖g x‖₊ : R8)) => show s < (‖g x‖₊ : R8) from j.trans hx).trans hs))
private noncomputable def bl (K : Type*) [RK K] (p : R) [Fact (1 ≤ p)] (k : ℕ) : be K p :=
 ⟨AEEqFun.mk (({k} : Set ℕ).indicator fun _ => (1 : K)) (mD.aestronglyMeasurable), by
  have hp : 0 < p := lY z1 (Fact.out : 1 ≤ p); rw [ak p 1 (aK _ _),as Measure.count hp {k} (1 : K)]
  simp [ENNReal.ofReal_lt_top]⟩
private lemma bm (K : Type*) [RK K] (p : R) [Fact (1 ≤ p)] (k : ℕ) :
 ((bl K p k).1 : ℕ → K) = ({k} : Set ℕ).indicator fun _ => (1 : K) := by
 funext n; exact bg (aK _ _) n
private lemma bn (K : Type*) [RK K] (p : R) [Fact (1 ≤ p)] (k : ℕ) : ‖bl K p k‖ = p := by
 have hp : 0 < p := lY z1 (Fact.out : 1 ≤ p); rw [LS.nd, ak p 1 (aA _ (congrFun (bm K p k))),
  as Measure.count hp {k} (1 : K)]
 simp [ENNReal.toReal_ofReal hp.le]
private lemma bo {K : Type*} [RK K] {p : R} [Fact (1 ≤ p)] {J : Type*} (S : Finset J)
 (v : J → be K p) :
 ((∑ i ∈ S, v i).1 : ℕ → K) = fun n => ∑ i ∈ S, ((v i).1 : ℕ → K) n := by
 classical
 induction S using Finset.induction_on with
 | empty =>
  have c : ∀ m, ((0 : ℕ →ₘ[Measure.count] K) : ℕ → K) m = 0 := bg D4; funext n; exact c n
 | @insert a S ha ih =>
  rw [sI ha]; have b := bg (aB (v a).1 (∑ i ∈ S, v i).1); funext n
  change (((v a).1 + (∑ i ∈ S, v i).1 : ℕ →ₘ[Measure.count] K) : ℕ → K) n = _; rw [b n,pA,ih,sI ha]
private lemma bp {K : Type*} [RK K] {p : R} [Fact (1 ≤ p)] (c : K) (v : be K p) :
 ((c • v).1 : ℕ → K) = fun n => c • ((v.1 : ℕ → K) n) := by
 have h := bg (aS c v.1); funext n; exact h n
private lemma bq (K : Type*) [RK K] (p : R) [Fact (1 ≤ p)] (A : Finset ℕ) (s : ℕ → K)
 (hσ : ∀ k ∈ A, ‖s k‖ = 1) :
 ‖∑ k ∈ A, s k • bl K p k‖ = p * (A.card : R) ^ (1 / p) := by
 have hp : 0 < p := lY z1 (Fact.out : 1 ≤ p); have a : ∀ n : ℕ,
  ‖((∑ k ∈ A, s k • bl K p k).1 : ℕ → K) n‖ = ‖((A : Set ℕ).indicator (fun _ => (1 : R)) n)‖ := by
  intro n; rw [bo]; simp_rw [bp,bm,qM]; by_cases hn : n ∈ A
  · rw [sE n (fun k _ c => by simp [Set.indicator_of_notMem (show n ∉ ({k} : Set ℕ) from c.symm)])
     (fun h => absurd hn h)]
    simp [hσ n hn,hn]
  · rw [sZ fun k hk => by
     simp [Set.indicator_of_notMem (show n ∉ ({k} : Set ℕ) from fun h => hn (h ▸ hk))]]
    simp [hn]
 have b : eN Measure.count p 1 ((∑ k ∈ A, s k • bl K p k).1 : ℕ → K) =
  eN Measure.count p 1 ((A : Set ℕ).indicator fun _ => (1 : R)) :=
  v8 (al p (aA _ fun n => (a n).le)) (al p (aA _ fun n => (a n).ge))
 rw [LS.nd, b, as Measure.count hp (A : Set ℕ) (1 : R), nnnorm_one, ENNReal.coe_one, u2, cS, tU,
  tO hp.le,
  ← tR, ENNReal.toReal_natCast]
private noncomputable def br (M : ℕ) : R := ∑ r ∈ Finset.range M, ((r : R) + 1)⁻¹
private lemma bs (M : ℕ) : 0 ≤ br M := sG fun _ _ => by positivity
private lemma bt {M : ℕ} (hM : 1 ≤ M) : 1 ≤ br M := by
 obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hM; rw [br,Finset.sum_range_succ']
 have a : 0 ≤ ∑ r ∈ Finset.range k, (((r + 1 : ℕ) : R) + 1)⁻¹ := sG fun _ _ => by positivity
 simp only [Nat.cast_zero,zero_add,inv_one]; linarith
private lemma bu (M : ℕ) : log ((M : R) + 1) ≤ br M := by
 induction M with
 | zero => simp [br]
 | succ k ih =>
  rw [br,sR,← br,Nat.cast_succ]; have b : (0 : R) < (k : R) + 1 := by positivity
  have a : log ((k : R) + 1 + 1) - log ((k : R) + 1) ≤ ((k : R) + 1)⁻¹ := by
   rw [← Real.log_div (by positivity) b.ne',
    show ((k : R) + 1 + 1) / ((k : R) + 1) = 1 + ((k : R) + 1)⁻¹ by field_simp]
   linarith [Real.log_le_sub_one_of_pos (show (0 : R) < 1 + ((k : R) + 1)⁻¹ by positivity)]
  linarith
private lemma bv (Q : Type*) [RK Q] {M : ℕ} (idx : Fin M → ℕ) (h6 : Function.Injective idx)
 (o : Fin M → Q) (hσ : ∀ r, ‖o r‖ = 1) :
 haveI : Fact (1 ≤ (2 : R)) := ⟨by norm_num⟩
 br M ≤ ‖∑ r : Fin M, ((((r.1 : R) + 1) ^ (-(1 / 2 : R)) : R) : Q) • (o r • bl Q 2 (idx r))‖ := by
 have : Fact (1 ≤ (2 : R)) := ⟨by norm_num⟩
 rcases Nat.eq_zero_or_pos M with rfl | U
 · simp [br]
 set v : be Q 2 := ∑ r : Fin M, ((((r.1 : R) + 1) ^ (-(1 / 2 : R)) : R) : Q) •
  (o r • bl Q 2 (idx r))
 have p : ∀ r : Fin M, ‖(v.1 : ℕ → Q) (idx r)‖ = ((r.1 : R) + 1) ^ (-(1 / 2 : R)) := by
  intro r; rw [bo]; dsimp only; rw [sE r]
  · simp only [bp,bm,iM (mem_singleton (idx r)),qM,u2,y1,rO,hσ r]
    exact aN (rP (by positivity) _)
  · intro j _ V
    simp only [bp,bm,qM]; have w : idx r ∉ ({idx j} : Set ℕ) := fun h => V (h6 (F6.mp h)).symm
    rw [F7 w,u3,u3]
  · intro h; exact absurd (mU r) h
 let a : ℕ → R := fun r => if r < M then ((r : R) + 1) ^ (-(1 / 2 : R)) else 0
 have l : ∀ r < M, a (r + 1) < a r := by
  intro r hr; by_cases d : r + 1 < M
  · simp only [a,x5 hr,x5 d]
    exact Real.rpow_lt_rpow_of_neg (by positivity) (by exact_mod_cast Gu (r + 1))
     (by norm_num)
  · simp only [a,x5 hr,x6 d]; positivity
 have c : ∀ r, 0 ≤ a r := fun r => by dsimp [a]; split_ifs <;> positivity
 have u : ∀ r (hr : r < M) (s : R), s ∈ Ioo (a (r + 1)) (a r) → ofReal (sqrt ((r : R) + 1)) ≤
   Measure.count {n : ℕ | ofReal s < (‖(v.1 : ℕ → Q) n‖₊ : R8)} ^ (1 / (2 : R)) := by
  intro r hr s hs; have H : (((Finset.univ.filter (fun j : Fin M => j.1 ≤ r)).image idx :
   Finset ℕ) : Set ℕ) ⊆ {n : ℕ | ofReal s < (‖(v.1 : ℕ → Q) n‖₊ : R8)} := by
   intro n hn; obtain ⟨j,hj,rfl⟩ := mB.mp hn; have J : j.1 ≤ r := (mH.mp hj).2; refine pM.mpr ?_
   rw [← oC,x0,p j]; refine (oJ (by positivity)).mpr (hs.2.trans_le ?_)
   simp only [a,x5 hr]; rcases C5 J with rfl | g
   · exact v9
   · exact (Real.rpow_lt_rpow_of_neg (by positivity)
      (by exact_mod_cast Nat.succ_lt_succ g) (by norm_num)).le
  have z : ((Finset.univ.filter (fun j : Fin M => j.1 ≤ r)).image idx).card = r + 1 := by
   rw [cJ _ h6]; have G : (Finset.univ.filter fun j : Fin M => j.1 ≤ r).card =
    (Finset.range (r + 1)).card :=
    Finset.card_bij (fun j _ => j.1) (fun j hj => mF.mpr (Nat.lt_succ_of_le (mH.mp hj).2))
     (fun _ _ _ _ h => Fin.ext h)
     (fun k hk => ⟨⟨k,(mF.mp hk).trans_le hr⟩, mH.mpr ⟨mU _,Nat.lt_succ_iff.mp (mF.mp hk)⟩, rfl⟩)
   rw [G,B0]
  have A : ((r + 1 : ℕ) : R8) ≤ Measure.count {n : ℕ | ofReal s < (‖(v.1 : ℕ → Q) n‖₊ : R8)} := by
   calc ((r + 1 : ℕ) : R8)
     = Measure.count (((Finset.univ.filter (fun j : Fin M => j.1 ≤ r)).image idx :
         Finset ℕ) : Set ℕ) := by rw [cS,z]
     _ ≤ _ := mM H
  rw [rQ,← oW (by positivity) (by norm_num)]
  refine eR ?_ (by norm_num)
  rw [oA (cA r) z0,oN,o1]; simpa [Nat.cast_add,Nat.cast_one] using A
 have E : (Finset.range M : Set ℕ).PairwiseDisjoint fun r => Ioo (a (r + 1)) (a r) := by
  intro r1 D r2 y w; have q : ∀ i j, i < j → j < M → a j ≤ a (i + 1) := by
   intro i j W hj; have S : i + 1 ≤ j := W; rcases C5 S with rfl | g
   · exact v9
   · simp only [a,x5 (g.trans hj),x5 hj]
     exact (Real.rpow_lt_rpow_of_neg (by positivity)
      (by exact_mod_cast Nat.succ_lt_succ g) (by norm_num)).le
  rcases lt_or_gt_of_ne w with g | O
  · exact dL.mpr fun s e f => E4.mpr (q r1 r2 g (mF.mp y)) (e.1.trans f.2)
  · exact dL.mpr fun s e f => E4.mpr (q r2 r1 O (mF.mp D)) (f.1.trans e.2)
 have t : ofReal (2 * ∑ r ∈ Finset.range M, sqrt ((r : R) + 1) * (a r - a (r + 1))) ≤
  eN Measure.count 2 1 (v.1 : ℕ → Q) := by
  rw [ar Measure.count (by norm_num : (0 : R) < 2),oM (by norm_num)]
  refine F5 ?_ _
  rw [q0 fun r hr => gN (A2 _) (I3.mpr (l r (mF.mp hr)).le)]
  calc (∑ r ∈ Finset.range M, ofReal (sqrt ((r : R) + 1) * (a r - a (r + 1))))
    ≤ ∑ r ∈ Finset.range M, ∫⁻ s in Ioo (a (r + 1)) (a r), Measure.count
        {n : ℕ | ofReal s < (‖(v.1 : ℕ → Q) n‖₊ : R8)} ^ (1 / (2 : R)) := by
        refine sL fun r hr => ?_
        have C : r < M := mF.mp hr
        calc ofReal (sqrt ((r : R) + 1) * (a r - a (r + 1)))
          = ∫⁻ _ in Ioo (a (r + 1)) (a r), ofReal (sqrt ((r : R) + 1)) := by
              rw [lK,vO,oM (A2 _)]
          _ ≤ _ := q2 mO (u r C)
    _ = ∫⁻ s in ⋃ r ∈ Finset.range M, Ioo (a (r + 1)) (a r), Measure.count
        {n : ℕ | ofReal s < (‖(v.1 : ℕ → Q) n‖₊ : R8)} ^ (1 / (2 : R)) :=
        (G7 E (fun _ _ => mO) _).symm
    _ ≤ _ := q1 fun s hs => by
        simp only [uM] at hs; obtain ⟨r,_,T⟩ := hs; exact mem_Ioi.mpr ((c (r + 1)).trans_lt T.1)
 have N : (∑ r ∈ Finset.range M, sqrt ((r : R) + 1) * (a r - a (r + 1))) = ∑ r ∈ Finset.range M,
   (sqrt ((r : R) + 1) - sqrt (r : R)) * a r := by
  have L : ∀ K ≤ M, (∑ r ∈ Finset.range K, sqrt ((r : R) + 1) * (a r - a (r + 1))) =
    (∑ r ∈ Finset.range K, (sqrt ((r : R) + 1) - sqrt (r : R)) * a r) - sqrt (K : R) * a K := by
   intro K _; induction K with
   | zero => simp
   | succ k ih =>
    rw [sR,sR,ih (by omega),Nat.cast_succ]
    ring
  rw [L M v9]; simp [a]
 have m : br M ≤ 2 * ∑ r ∈ Finset.range M, sqrt ((r : R) + 1) * (a r - a (r + 1)) := by
  rw [N,sM,br]; refine sL fun r hr => ?_
  have C : r < M := mF.mp hr; have d : (0 : R) < (r : R) + 1 := by positivity
  have b : 0 < sqrt ((r : R) + 1) := sqrt_pos.mpr d; have B : a r = (sqrt ((r : R) + 1))⁻¹ := by
   simp only [a,x5 C,rQ,Real.rpow_neg d.le,v3]
  have x : (sqrt ((r : R) + 1))⁻¹ ≤ 2 * (sqrt ((r : R) + 1) - sqrt (r : R)) := by
   have F : (sqrt ((r : R) + 1) - sqrt (r : R)) * (sqrt ((r : R) + 1) + sqrt (r : R)) = 1 := by
    rw [u5,← sq_sub_sq,sq_sqrt d.le,sq_sqrt (cA r)]; ring
   have P : sqrt ((r : R) + 1) + sqrt (r : R) ≤ 2 * sqrt ((r : R) + 1) := by
    have := A1 (show (r : R) ≤ (r : R) + 1 by linarith)
    linarith
   rw [inv_le_iff_one_le_mul₀ b]
   calc (1 : R) = (sqrt ((r : R) + 1) - sqrt (r : R)) *
         (sqrt ((r : R) + 1) + sqrt (r : R)) := F.symm
     _ ≤ (sqrt ((r : R) + 1) - sqrt (r : R)) * (2 * sqrt ((r : R) + 1)) := gL P
          (I3.mpr (A1 (by linarith)))
     _ = 2 * (sqrt ((r : R) + 1) - sqrt (r : R)) * sqrt ((r : R) + 1) := by ring
  calc ((r : R) + 1)⁻¹ = (sqrt ((r : R) + 1))⁻¹ * (sqrt ((r : R) + 1))⁻¹ := by
        rw [← mul_inv,Real.mul_self_sqrt d.le]
    _ ≤ 2 * (sqrt ((r : R) + 1) - sqrt (r : R)) * a r := by
        rw [B]; exact gR x (inv_nonneg.mpr b.le)
    _ = 2 * ((sqrt ((r : R) + 1) - sqrt (r : R)) * a r) := by ring
 refine m.trans ?_
 rw [LS.nd]; have h := tM v.2.ne t; rwa [tO ((bs M).trans m)] at h
private lemma bw {K : Type*} [RK K] {p : R} (hp : 1 ≤ p) {g : R → K} (hg : AEMeasurable g uI) :
 (∫⁻ t, (‖g t‖₊ : R8) ∂uI) ≤ eN uI p 1 g := by
 have h1 := bi uI hg; rw [h1,aj,aj]; refine q2 mG fun t ht => ?_
 simp only [v3,inv_one,sub_self,Real.rpow_zero,o1,u1]; by_cases b : t < 1
 · have c : (1 : R) ≤ t ^ (p⁻¹ - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht b.le
     (sub_nonpos.mpr (inv_le_one_of_one_le₀ hp))
   calc dR uI g t
     = 1 * dR uI g t := (u1 _).symm
     _ ≤ ofReal (t ^ (p⁻¹ - 1)) * dR uI g t := mul_le_mul_left (by simpa using oL c) _
 · have a : dR uI g t = 0 := by
    have hμ : uI univ ≤ ENNReal.ofReal t := by
     simp only [unitIntervalMeasure,rV,vO,v1,o1]; simpa using oL (E4.mp b)
    rw [dR]; exact nonpos_iff_eq_zero.mp (sInf_le (pM.mpr ((mM (sU _)).trans hμ)))
   simp [a]
private noncomputable def bx (K : Type*) [RK K] (p : R) [Fact (1 ≤ p)] :
 bf K p →L[K] Lp K 1 uI := by
 have a : ∀ g : bf K p, MemLp (g.1 : R → K) 1 uI := fun g => ⟨g.1.aestronglyMeasurable, by
   rw [F3]; refine lX ?_ g.2; simpa [enorm_eq_nnnorm] using bw (Fact.out : 1 ≤ p) g.1.aemeasurable⟩
 exact LinearMap.mkContinuous
  { toFun := fun g => (a g).toLp (g.1 : R → K)
    map_add' := fun g1 g2 => by
     rw [lE]; filter_upwards [(a (g1 + g2)).coeFn_toLp, aB g1.1 g2.1, lB ((a g1).toLp _)
      ((a g2).toLp _),
      (a g1).coeFn_toLp, (a g2).coeFn_toLp] with t h1 h2 h3 h4 h5
     change _ = _ at h1; rw [h1]
     have b : (((g1 + g2).1 : R →ₘ[uI] K) : R → K) t = (g1.1 : R → K) t + (g2.1 : R → K) t := h2
     rw [b,h3,pA,h4,h5]
    map_smul' := fun c g => by
     dsimp [RingHom.id_apply]; rw [lE]
     filter_upwards [(a (c • g)).coeFn_toLp, aS c g.1, lS c ((a g).toLp _),
      (a g).coeFn_toLp] with t h1 h2 h3 h4
     exact h1.trans (h2.trans (by rw [h3,pS,pS,h4])) }
  1 (fun g => by
   rw [u1,D5,D6,lT,F3,LS.nd]; refine tM g.2.ne ?_
   simpa [enorm_eq_nnnorm] using bw (Fact.out : 1 ≤ p) g.1.aemeasurable)
private lemma bz (K : Type*) [RK K] (p : R) [Fact (1 ≤ p)] : ‖bx K p‖ ≤ 1 := D1 _ z0 fun g => by
  have hmg : MemLp (g.1 : R → K) 1 uI := ⟨g.1.aestronglyMeasurable, F3.trans_lt
    (lX (by simpa [enorm_eq_nnnorm] using bw (Fact.out : 1 ≤ p) g.1.aemeasurable) g.2)⟩
  have hcoe : (bx K p g : R → K) =ᵐ[uI] (g.1 : R → K) := hmg.coeFn_toLp
  rw [u1,lD,eLpNorm_congr_ae hcoe,F3,LS.nd]; exact tM g.2.ne (by
   simpa [enorm_eq_nnnorm] using bw (Fact.out : 1 ≤ p) g.1.aemeasurable)
private noncomputable def bA (K : Type*) [RK K] (p : R) [Fact (1 ≤ p)]
 (E : Set R) (hE : MT E) : bf K p →L[K] bf K p := by
 have b : ∀ g : bf K p, eN uI p 1 (E.indicator (g.1 : R → K)) ≤ eN uI p 1 (g.1 : R → K) := fun g =>
  al p (aA _ fun t => C1 (s := E) _ t)
 exact LinearMap.mkContinuous
  { toFun := fun g =>
     ⟨AEEqFun.mk (E.indicator (g.1 : R → K)) (g.1.aestronglyMeasurable.indicator hE), by
      rw [ak p 1 (aK _ _)]; exact lX (b g) g.2⟩
    map_add' := fun g1 g2 => LS.ext <| AEEqFun.ext <| by
     filter_upwards [aK (E.indicator ((g1 + g2).1 : R → K))
      ((g1 + g2).1.aestronglyMeasurable.indicator hE),
      aB g1.1 g2.1,
      aB (AEEqFun.mk (E.indicator (g1.1 : R → K)) (g1.1.aestronglyMeasurable.indicator hE))
       (AEEqFun.mk (E.indicator (g2.1 : R → K)) (g2.1.aestronglyMeasurable.indicator hE)),
      aK (E.indicator (g1.1 : R → K)) (g1.1.aestronglyMeasurable.indicator hE),
      aK (E.indicator (g2.1 : R → K)) (g2.1.aestronglyMeasurable.indicator hE)]
      with t h1 h2 h3 h4 h5
     have a : ((g1 + g2).1 : R → K) t = (g1.1 : R → K) t + (g2.1 : R → K) t := h2; rw [h1]
     exact (h3.trans (by
      rw [pA,h4,h5]; by_cases ht : t ∈ E <;> simp [ht,a])).symm
    map_smul' := fun c g => LS.ext <| AEEqFun.ext <| by
     dsimp [RingHom.id_apply]; filter_upwards [aK (E.indicator ((c • g).1 : R → K))
      ((c • g).1.aestronglyMeasurable.indicator hE),
      aS c g.1,
      aS c (AEEqFun.mk (E.indicator (g.1 : R → K)) (g.1.aestronglyMeasurable.indicator hE)),
      aK (E.indicator (g.1 : R → K)) (g.1.aestronglyMeasurable.indicator hE)]
      with t h1 h2 h3 h4
     rw [h1]; exact (h3.trans (by
      have a : ((c • g).1 : R → K) t = c • (g.1 : R → K) t := h2
      rw [pS,h4]; by_cases ht : t ∈ E <;> simp [ht,a])).symm }
  1 (fun g => by
   rw [u1]; change (eN uI p 1 (AEEqFun.mk _ _)).toReal ≤ ‖g‖
   rw [LS.nd,ak p 1 (aK _ _)]; exact tM g.2.ne (b g))
private lemma bB (K : Type*) [RK K] (p : R) [Fact (1 ≤ p)] (E : Set R) (hE : MT E) :
 bA K p E hE + bA K p Eᶜ hE.compl = ContinuousLinearMap.id K (bf K p) := by
 ext1 g
 refine LS.ext (AEEqFun.ext ?_)
 filter_upwards [aB (bA K p E hE g).1 (bA K p Eᶜ hE.compl g).1, aK (E.indicator (g.1 : R → K))
  (g.1.aestronglyMeasurable.indicator hE),
  aK (Eᶜ.indicator (g.1 : R → K)) (g.1.aestronglyMeasurable.indicator hE.compl)]
  with t h1 h2 h3
 have a : (((bA K p E hE g + bA K p Eᶜ hE.compl g).1 : R →ₘ[uI] K) : R → K) t =
  ((bA K p E hE g).1 : R → K) t + ((bA K p Eᶜ hE.compl g).1 : R → K) t := h1
 have b : ((bA K p E hE g).1 : R → K) t = E.indicator (g.1 : R → K) t := h2
 have c : ((bA K p Eᶜ hE.compl g).1 : R → K) t = Eᶜ.indicator (g.1 : R → K) t := h3
 exact a.trans (by rw [b,c]; by_cases ht : t ∈ E <;> simp [ht])
private lemma bC {Q : Type*} [RK Q] {p : ℝ} (h6 : 1 < p) [Fact (1 ≤ p)] {E : ℕ → Type*}
 [∀ m, NG (E m)] [∀ m, NS Q (E m)]
 (T : be Q p →L[Q] lp E 1) :
 ∀ e > 0, ∃ N : ℕ, ∀ k : ℕ, (∑' m : ℕ, ‖T (bl Q p k) (m + N)‖) < e := by
 have X : 0 < p := z1.trans h6; let R : ℕ → ℕ → ℝ := fun N k => ∑' m : ℕ, ‖T (bl Q p k) (m + N)‖
 have y : ∀ k : ℕ, Sm fun m : ℕ => ‖T (bl Q p k) m‖ := fun k => by
  simpa using (lp.memℓp (T (bl Q p k))).summable z1
 have ko : ∀ N k, Sm fun m : ℕ => ‖T (bl Q p k) (m + N)‖ := fun N k => (y k).comp_injective (D3 N)
 have b : ∀ N k, 0 ≤ R N k := fun N k => tsum_nonneg fun _ => nN _
 have l : ∀ {N1 N2 : ℕ} (h : N1 ≤ N2) (k : ℕ),
  R N1 k - R N2 k = ∑ m ∈ Finset.Ico N1 N2, ‖T (bl Q p k) m‖ := by
  intro N1 N2 h k; have h1 := (y k).sum_add_tsum_nat_add N1
  have h2 := (y k).sum_add_tsum_nat_add N2; have h3 : (∑ m ∈ Finset.range N2, ‖T (bl Q p k) m‖) =
   (∑ m ∈ Finset.range N1, ‖T (bl Q p k) m‖) + ∑ m ∈ Finset.Ico N1 N2, ‖T (bl Q p k) m‖ := by
   rw [← B9 _ h]
  change (∑' m, ‖T (bl Q p k) (m + N1)‖) - (∑' m, ‖T (bl Q p k) (m + N2)‖) = _; linarith
 have n : ∀ k, Antitone (fun N => R N k) := fun k N1 N2 h => I3.mp
  ((l h k).symm ▸ sG fun _ _ => nN _)
 have hW : ∀ N k, R N k ≤ ‖T‖ * p := fun N k => by
  refine (n k (Nat.zero_le N)).trans ?_
  have h0 : R 0 k = ‖T (bl Q p k)‖ := by rw [lW z1]; simp [R]
  exact (h0.trans_le (T.le_opNorm _)).trans_eq (by rw [bn Q p k])
 have g : ∀ k, Tendsto (fun N => R N k) atTop (𝓝 0) := fun k => tendsto_sum_nat_add
  fun m => ‖T (bl Q p k) m‖
 have j : ∀ N, IsBoundedUnder (· ≤ ·) atTop (fun k => R N k) := fun N =>
  ⟨‖T‖ * p,eventually_map.mpr (j8 fun k => hW N k)⟩
 have kb : ∀ N, IsBoundedUnder (· ≥ ·) atTop (fun k => R N k) := fun N =>
  ⟨0,eventually_map.mpr (j8 fun k => b N k)⟩
 let z : ℕ → ℝ := fun N => limsup (fun k => R N k) atTop; have f : ∀ N, 0 ≤ z N := fun N =>
  le_limsup_of_frequently_le (Frequently.of_forall fun k => b N k) (j N)
 set a : ℝ := ⨅ N, z N; have w : 0 ≤ a := le_ciInf f; have B : a = 0 := by
  refine v8 ?_ w
  by_contra ke
  have V : 0 < a := not_le.mp ke
  have hD : Tendsto (fun M : ℕ => (‖T‖ * p) * (M : ℝ) ^ (1 / p - 1)) atTop (𝓝 0) := by
   have kc : 1 / p - 1 < 0 := sub_neg.mpr ((div_lt_one X).mpr h6)
   simpa using ((tendsto_rpow_neg_atTop (neg_pos.mpr kc)).comp
    tendsto_natCast_atTop_atTop).const_mul (‖T‖ * p)
  obtain ⟨M0,kl⟩ := (tP.mp hD) (a / 2) (v6 V); set M : ℕ := max M0 1
  have W : 0 < M := lY z1 (x1 M0 1); have h7 : (0 : ℝ) < M := cP.mpr W
  have km : ‖T‖ * p * (M : ℝ) ^ (1 / p) < a / 2 * (M : ℝ) := by
   have h1 := kl M (x2 M0 1); rw [j0,v1,aN (by positivity)] at h1
   have h2 := E3 h1 h7; rwa [u4,← Real.rpow_add_one h7.ne',sub_add_cancel] at h2
  set d : ℝ := a / 10; have t : 0 < d := by positivity
  obtain ⟨N0,hI⟩ := exists_lt_of_ciInf_lt (A7 a t)
  obtain ⟨K0,k9⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hI (j N0))
  have k7 : ∀ q : ℕ × ℕ, ∃ q' : ℕ × ℕ, max K0 (q.1 + 1) ≤ q'.1 ∧ q.2 < q'.2 ∧
   a - d < R q.2 q'.1 ∧ R q'.2 q'.1 < d := by
   intro ⟨kPrev,NCur⟩; have G : a - d < z NCur := (sub_lt_self a t).trans_le
    (ciInf_le ⟨0, fun _ ⟨N,hN⟩ => hN ▸ f N⟩ NCur)
   have k3 := frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop (b NCur)) G
   obtain ⟨kNext,h8,k8⟩ := Filter.frequently_atTop.mp k3 (max K0 (kPrev + 1))
   obtain ⟨N1,hY⟩ := (tP.mp (g kNext)) d t
   refine ⟨(kNext, max N1 (NCur + 1)), h8, lY (Gu _) (x1 _ _), k8, ?_⟩
   have h := hY (max N1 (NCur + 1)) (x2 _ _); rwa [j0,v1,aN (b _ _)] at h
  choose next c using k7
  let seq : ℕ → ℕ × ℕ := fun r => Nat.rec (K0, N0) (fun _ q => next q) r
  let idx : ℕ → ℕ := fun r => (next (seq r)).1; let cut : ℕ → ℕ := fun r => (seq r).2
  have kf : ∀ r, cut (r + 1) = (next (seq r)).2 := fun _ => rfl
  have u : ∀ r, cut r < cut (r + 1) := fun r => (c (seq r)).2.1
  have v : StrictMono cut := strictMono_nat_of_lt_succ u
  have F : ∀ r, K0 ≤ idx r := fun r => (x2 _ _).trans (c (seq r)).1
  have o : StrictMono idx := strictMono_nat_of_lt_succ fun r => by
   have h := (x1 K0 ((seq (r + 1)).1 + 1)).trans (c (seq (r + 1))).1; exact Nat.lt_of_succ_le h
  have J : ∀ r, a - 2 * d <
   ∑ m ∈ Finset.Ico (cut r) (cut (r + 1)), ‖T (bl Q p (idx r)) m‖ := fun r => by
   rw [← l (u r).le (idx r)]; have h1 := (c (seq r)).2.2.1; have h2 := (c (seq r)).2.2.2; linarith
  set A : Finset ℕ := (Finset.range M).image idx; have U : A.card = M := by rw [cJ _ o.injective,B0]
  set x : be Q p := ∑ r ∈ Finset.range M, bl Q p (idx r); have O : ‖x‖ = p * (M : ℝ) ^ (1 / p) := by
   have ho : x = ∑ k ∈ A, (1 : Q) • bl Q p k := by
    simp only [one_smul,A,B6 (fun _ _ _ _ h => o.injective h),x]
   rw [ho,bq Q p A (fun _ => 1) (fun _ _ => norm_one),U]
  have kg : ‖T x‖ ≤ ‖T‖ * p * (M : ℝ) ^ (1 / p) := by simpa [O,mul_assoc] using T.le_opNorm x
  have k4 : (Finset.range M : Set ℕ).PairwiseDisjoint fun r =>
   Finset.Ico (cut r) (cut (r + 1)) := by
   intro r1 _ r2 _ i; rcases lt_or_gt_of_ne i with G | kj
   · exact I2.mpr fun m C k2 => E4.mpr ((v.monotone (Gq G)).trans
       (mJ.mp k2).1) (mJ.mp C).2
   · exact I2.mpr fun m C k2 => E4.mpr ((v.monotone (Gq kj)).trans
       (mJ.mp C).1) (mJ.mp k2).2
  have H : (∑ r ∈ Finset.range M, ∑ m ∈ Finset.Ico (cut r) (cut (r + 1)), ‖T x m‖) ≤ ‖T x‖ := by
   rw [← Finset.sum_biUnion k4,lW z1]; simp only [Gc,j9,v3,inv_one]
   have kk : Sm fun m => ‖T x m‖ := by simpa using (lp.memℓp (T x)).summable z1
   exact kk.sum_le_tsum _ fun _ _ => nN _
  have Z : ∀ r ∈ Finset.range M, (∑ m ∈ Finset.Ico (cut r) (cut (r + 1)), ‖T (bl Q p (idx r)) m‖) -
    (∑ s ∈ (Finset.range M).erase r, ∑ m ∈ Finset.Ico (cut r) (cut (r + 1)), ‖T (bl Q p (idx s)) m‖)
     ≤
    ∑ m ∈ Finset.Ico (cut r) (cut (r + 1)), ‖T x m‖ := by
   intro r hr; rw [B8,← I0]; refine sL fun m _ => ?_
   have S : T (bl Q p (idx r)) m =
    T x m - ∑ s ∈ (Finset.range M).erase r, T (bl Q p (idx s)) m := by
    have kq : T x m = ∑ s ∈ Finset.range M, T (bl Q p (idx s)) m := by
     have kd : T x = ∑ s ∈ Finset.range M, T (bl Q p (idx s)) := E1 T _ _
     rw [kd,lp.coeFn_sum,Finset.sum_apply]
    rw [kq,← Gj _ _ hr,add_sub_cancel_right]
   have kr : ‖T (bl Q p (idx r)) m‖ ≤
    ‖T x m‖ + ∑ s ∈ (Finset.range M).erase r, ‖T (bl Q p (idx s)) m‖ := by
    rw [S]; exact (norm_sub_le _ _).trans (u8 (nS _ _) _)
   linarith
  have kt : (∑ r ∈ Finset.range M, ∑ s ∈ (Finset.range M).erase r, ∑ m ∈ Finset.Ico (cut r)
   (cut (r + 1)), ‖T (bl Q p (idx s)) m‖) ≤
   (M : ℝ) * (3 * d) := by
   have h9 : (∑ r ∈ Finset.range M, ∑ s ∈ (Finset.range M).erase r,
    (R (cut r) (idx s) - R (cut (r + 1)) (idx s))) =
    ∑ s ∈ Finset.range M, ∑ r ∈ (Finset.range M).erase s,
     (R (cut r) (idx s) - R (cut (r + 1)) (idx s)) := by
    trans ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
     if s = r then 0 else R (cut r) (idx s) - R (cut (r + 1)) (idx s)
    · refine sC rfl fun r hr => ?_
      rw [← Gj _ _ hr,x5 rfl,zero_add]
      exact sC rfl fun s hs => (x6 (Finset.ne_of_mem_erase hs)).symm
    · rw [B8]
      refine sC rfl fun s hs => ?_
      rw [← Gj _ _ hs,x5 rfl,zero_add]
      exact sC rfl fun r hr => x6 (Finset.ne_of_mem_erase hr).symm
   simp_rw [← l (u _).le _]; rw [h9]
   have Y : ∀ s ∈ Finset.range M, (∑ r ∈ (Finset.range M).erase s,
    (R (cut r) (idx s) - R (cut (r + 1)) (idx s))) ≤ 3 * d := by
    intro s hs; have hG : (∑ r ∈ (Finset.range M).erase s,
     (R (cut r) (idx s) - R (cut (r + 1)) (idx s))) =
     (∑ r ∈ Finset.range s, (R (cut r) (idx s) - R (cut (r + 1)) (idx s))) +
      ∑ r ∈ Finset.Ico (s + 1) M, (R (cut r) (idx s) - R (cut (r + 1)) (idx s)) := by
     have kn : (Finset.range M).erase s = Finset.range s ∪ Finset.Ico (s + 1) M := by
      ext r; simp only [Finset.mem_erase,mF,Finset.mem_union,mJ]
      have := mF.mp hs; omega
     rw [kn, Finset.sum_union (I2.mpr fun r k5 k0 => by
      have := mF.mp k5; have := (mJ.mp k0).1; omega)]
    rw [hG]; have ks : (∑ r ∈ Finset.range s, (R (cut r) (idx s) - R (cut (r + 1)) (idx s))) =
     R (cut 0) (idx s) - R (cut s) (idx s) := by
     have hh : ∀ K, (∑ r ∈ Finset.range K, (R (cut r) (idx s) - R (cut (r + 1)) (idx s))) =
      R (cut 0) (idx s) - R (cut K) (idx s) := fun K => by
      induction K with
      | zero => simp
      | succ k ih => rw [sR,ih]; ring
     exact hh s
    have ki : (∑ r ∈ Finset.Ico (s + 1) M,
     (R (cut r) (idx s) - R (cut (r + 1)) (idx s))) ≤ R (cut (s + 1)) (idx s) := by
     have k1 : s + 1 ≤ M := mF.mp hs; have P : ∀ K, s + 1 ≤ K →
      (∑ r ∈ Finset.Ico (s + 1) K, (R (cut r) (idx s) - R (cut (r + 1)) (idx s))) =
       R (cut (s + 1)) (idx s) - R (cut K) (idx s) := by
      intro K hK; induction K, hK using Nat.le_induction with
      | base => simp
      | succ k kp ih => rw [Gn kp,ih]; ring
     rw [P M k1]; linarith [b (cut M) (idx s)]
    have h1 : R (cut 0) (idx s) < a + d := k9 (idx s) (F s)
    have h2 : a - d < R (cut s) (idx s) := (c (seq s)).2.2.1
    have h3 : R (cut (s + 1)) (idx s) < d := (c (seq s)).2.2.2; linarith
   calc (∑ s ∈ Finset.range M, _) ≤ ∑ _ ∈ Finset.range M, (3 * d) := sL Y
     _ = (M : ℝ) * (3 * d) := by simp
  have k6 : (M : ℝ) * (a - 2 * d) ≤ ∑ r ∈ Finset.range M,
    ∑ m ∈ Finset.Ico (cut r) (cut (r + 1)), ‖T (bl Q p (idx r)) m‖ := by
   calc (M : ℝ) * (a - 2 * d) = ∑ _ ∈ Finset.range M, (a - 2 * d) := by
          rw [sK,B0,nM]
     _ ≤ _ := sL fun r _ => (J r).le
  have kh : a / 2 * (M : ℝ) ≤ ‖T x‖ := by
   have D := sL Z; rw [I0] at D
   have h5 : (M : ℝ) * (a - 5 * d) = a / 2 * (M : ℝ) := by dsimp [d]; ring
   linarith
  linarith
 intro e hε; have G : a < e := B ▸ hε; obtain ⟨N1,hY⟩ := exists_lt_of_ciInf_lt G
 obtain ⟨K0,k9⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hY (j N1))
 have ka : ∀ k : ℕ, ∃ Nk : ℕ, R Nk k < e := fun k => by
  obtain ⟨Nk,hO⟩ := (tP.mp (g k)) e hε
  exact ⟨Nk,by simpa [Real.dist_eq,abs_of_nonneg (b Nk k)] using hO Nk v9⟩
 choose Nk hO using ka
 refine ⟨max N1 ((Finset.range K0).sup Nk),fun k => ?_⟩
 by_cases hk : k < K0
 · exact (n k ((Gf (mF.mpr hk)).trans (x1 _ _))).trans_lt
    (hO k)
 · exact (n k (x2 _ _)).trans_lt (k9 k (E4.mp hk))
private def bD (K : Type*) [RK K] (b : Bool) : K := if b then 1 else -1
private lemma bE (K : Type*) [RK K] (b : Bool) : ‖bD K b‖ = 1 := by cases b <;> simp [bD]
private noncomputable def bG {M : ℕ} (F : (Fin M → Bool) → R) : R := ((2 : R) ^ M)⁻¹ * ∑ s : Fin M →
 Bool, F s
private lemma bH (M : ℕ) : (Fintype.card (Fin M → Bool) : R) = (2 : R) ^ M := by simp
private lemma bI (M : ℕ) (c : R) : bG (M := M) (fun _ => c) = c := by simp [bG]
private lemma bJ {M : ℕ} (F G : (Fin M → Bool) → R) : bG (fun s => F s + G s) = bG F + bG G := by
 simp [bG,Finset.sum_add_distrib,mul_add]
private lemma bK {M : ℕ} {J : Type*} (S : Finset J) (F : J → (Fin M → Bool) → R) :
 bG (fun s => ∑ i ∈ S, F i s) = ∑ i ∈ S, bG (F i) := by
 simp only [bG,sM]; rw [B8]
private lemma bL {M : ℕ} {F G : (Fin M → Bool) → R} (h : ∀ s, F s ≤ G s) : bG F ≤ bG G :=
 gL (sL fun s _ => h s) (by positivity)
private lemma bM {M : ℕ} {F : (Fin M → Bool) → R} (h : ∀ s, 0 ≤ F s) : 0 ≤ bG F :=
 gN (by positivity) (sG fun s _ => h s)
private lemma bN {M : ℕ} (F : (Fin (M + 1) → Bool) → R) : bG F = 2⁻¹ * bG
 (fun s : Fin M → Bool => F (Fin.snoc s true)) +
  2⁻¹ * bG (fun s : Fin M → Bool => F (Fin.snoc s false)) := by
 have a : (∑ s : Fin (M + 1) → Bool, F s) = (∑ s : Fin M → Bool, F (Fin.snoc s true)) +
   ∑ s : Fin M → Bool, F (Fin.snoc s false) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (M + 1) => Bool)).sum_comp F, Fintype.sum_prod_type,
   Fintype.sum_bool]
  rfl
 rw [bG,bG,bG,a,pow_succ]; ring
private lemma bO {M : ℕ} {F : (Fin M → Bool) → R} (hF : ∀ s, 0 ≤ F s) :
 bG (fun s => sqrt (F s)) ≤ sqrt (bG F) := by
 rw [← sqrt_sq (bM fun s => A2 (F s))]; refine A1 ?_
 have a : (∑ s : Fin M → Bool, sqrt (F s) * (1 : R)) ^ 2 ≤
  (∑ s : Fin M → Bool, sqrt (F s) ^ 2) * (∑ _ : Fin M → Bool, (1 : R) ^ 2) :=
  Gv Finset.univ (fun s => sqrt (F s)) (fun _ => 1)
 simp only [u2, one_pow, sK, cU, nM, Go, Gp, Fintype.card_fun, j6,
  Fintype.card_bool] at a
 have b : (∑ s : Fin M → Bool, sqrt (F s) ^ 2) = ∑ s, F s := sC rfl fun s _ => sq_sqrt (hF s)
 rw [b] at a; have h2 : (0 : R) < (2 : R) ^ M := by positivity
 rw [bG,mul_pow]
 calc (((2 : R) ^ M)⁻¹) ^ 2 * (∑ s, sqrt (F s)) ^ 2
   ≤ (((2 : R) ^ M)⁻¹) ^ 2 * ((∑ s, F s) * (2 : R) ^ M) := gL a (by positivity)
   _ = bG F := by rw [bG]; field_simp
private lemma bP {M : ℕ} {F : (Fin M → Bool) → R} (hF : ∀ s, 0 ≤ F s) :
 bG (fun s => (F s) ^ (1 / 4 : R)) ≤ (bG F) ^ (1 / 4 : R) := by
 have a : ∀ x : R, 0 ≤ x → x ^ (1 / 4 : R) = sqrt (sqrt x) := fun x hx => by
  rw [rQ,rQ,← rM hx]; norm_num
 calc bG (fun s => (F s) ^ (1 / 4 : R))
   = bG (fun s => sqrt (sqrt (F s))) := by
       simp_rw [fun s => a (F s) (hF s)]
   _ ≤ sqrt (bG fun s => sqrt (F s)) := bO fun _ => A2 _
   _ ≤ sqrt (sqrt (bG F)) := A1 (bO hF)
   _ = (bG F) ^ (1 / 4 : R) := (a _ (bM hF)).symm
private lemma bQ (K : Type*) [RK K] {E : Type*} [NG E] [NS K E] {M : ℕ} (z : Fin M → E) (r : Fin M)
 :
 ‖z r‖ ≤ bG (fun s => ‖∑ j : Fin M, bD K (s j) • z j‖) := by
 let flip : (Fin M → Bool) ≃ (Fin M → Bool) :=
  { toFun := fun s => Function.update s r (!s r)
    invFun := fun s => Function.update s r (!s r)
    left_inv := fun s => by ext j; by_cases h : j = r <;> simp [h]
    right_inv := fun s => by ext j; by_cases h : j = r <;> simp [h] }
 have b : ∀ s : Fin M → Bool,
  2 * ‖z r‖ ≤ ‖∑ j, bD K (s j) • z j‖ + ‖∑ j, bD K (flip s j) • z j‖ := by
  intro s; have c : (∑ j, bD K (s j) • z j) - (∑ j, bD K (flip s j) • z j) =
   (2 : K) • (bD K (s r) • z r) := by
   rw [← I0,sE r]
   · simp only [flip,Equiv.coe_fn_mk,Function.update_self]
     cases s r
     · simp only [bD, Bool.false_eq_true, ↓reduceIte, Bool.not_false, neg_one_smul, one_smul,
        two_smul]; abel
     · simp only [bD, ↓reduceIte, Bool.not_true, Bool.false_eq_true, one_smul, neg_one_smul,
        sub_neg_eq_add, two_smul]
   · intro j _ d; simp [flip,Function.update_of_ne d]
   · intro h; exact absurd (mU r) h
  have h := norm_sub_le (∑ j, bD K (s j) • z j) (∑ j, bD K (flip s j) • z j)
  rw [c,y3,show ‖(2 : K)‖ = 2 by norm_num,y3,bE,u1] at h
  exact h
 have a : bG (fun s => ‖∑ j, bD K (flip s j) • z j‖) = bG (fun s => ‖∑ j, bD K (s j) • z j‖) := by
  simp only [bG]; congr 1; exact flip.sum_comp fun s => ‖∑ j, bD K (s j) • z j‖
 have e := bL b; rw [bI,bJ,a] at e; linarith
private lemma bR (K : Type*) [RK K] (a b : K) :
 2⁻¹ * ‖a + b‖ ^ 2 + 2⁻¹ * ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
 have c : ∀ u : K, ‖u‖ ^ 2 = RCLike.re u ^ 2 + RCLike.im u ^ 2 := fun u =>
  by rw [RCLike.norm_sq_eq_def]; ring
 simp only [c,map_add,map_sub]; ring
private lemma bS (K : Type*) [RK K] (a b : K) : 2⁻¹ * ‖a + b‖ ^ 4 + 2⁻¹ * ‖a - b‖ ^ 4 ≤
  ‖a‖ ^ 4 + 6 * ‖a‖ ^ 2 * ‖b‖ ^ 2 + ‖b‖ ^ 4 := by
 have h4 : ∀ u : K, ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := fun u => by ring
 have c : ∀ u : K, ‖u‖ ^ 2 = RCLike.re u ^ 2 + RCLike.im u ^ 2 := fun u =>
  by rw [RCLike.norm_sq_eq_def]; ring
 simp only [h4,c,map_add,map_sub]
 have d : 0 ≤ (RCLike.re a * RCLike.im b - RCLike.im a * RCLike.re b) ^ 2 := v7 _; linarith
private lemma bT (K : Type*) [RK K] {M : ℕ} (z : Fin M → K) :
 bG (fun s => ‖∑ j : Fin M, bD K (s j) * z j‖ ^ 2) = ∑ j : Fin M, ‖z j‖ ^ 2 := by
 induction M with
 | zero => simp [bG]
 | succ k ih =>
  rw [bN]; have c : ∀ (s : Fin k → Bool) (b : Bool), (∑ j : Fin (k + 1), bD K
   (Fin.snoc (α := fun _ => Bool) s b j) * z j) =
    (∑ j : Fin k, bD K (s j) * z j.castSucc) + bD K b * z (Fin.last k) := by
   intro s b; rw [Gg,add_comm]; simp [Fin.snoc_castSucc,Fin.snoc_last,add_comm]
  simp_rw [c]; simp only [bD,↓reduceIte,Bool.false_eq_true,u1,neg_one_mul,← v2]
  have d : 2⁻¹ * bG (fun s : Fin k → Bool => ‖(∑ j, bD K (s j) * z j.castSucc) + z (Fin.last k)‖ ^
   2) +
   2⁻¹ * bG (fun s : Fin k → Bool => ‖(∑ j, bD K (s j) * z j.castSucc) - z (Fin.last k)‖ ^ 2) =
   bG (fun s : Fin k → Bool => ‖∑ j, bD K (s j) * z j.castSucc‖ ^ 2 + ‖z (Fin.last k)‖ ^ 2) := by
   simp only [bG]; have e := fun s : Fin k → Bool => bR K (∑ j, bD K (s j) * z j.castSucc)
    (z (Fin.last k))
   rw [sM,sM,sM,sM,sM,← sA]; refine sC rfl fun s _ => ?_
   have h := x8 (((2 : R) ^ k)⁻¹ * ·) (e s); linarith
  have a : bG (fun s : Fin k → Bool => ‖∑ j, bD K (s j) * z j.castSucc‖ ^ 2 + ‖z (Fin.last k)‖ ^ 2)
   =
   (∑ j : Fin k, ‖z j.castSucc‖ ^ 2) + ‖z (Fin.last k)‖ ^ 2 := by
   rw [bJ,ih,bI]
  exact d.trans (a.trans (Gg (fun j : Fin (k + 1) => ‖z j‖ ^ 2)).symm)
private lemma bU (K : Type*) [RK K] {M : ℕ} (z : Fin M → K) : bG
 (fun s => ‖∑ j : Fin M, bD K (s j) * z j‖ ^ 4) ≤ 3 * (∑ j : Fin M, ‖z j‖ ^ 2) ^ 2 := by
 induction M with
 | zero => simp [bG]
 | succ k ih =>
  rw [bN]; have a : ∀ (s : Fin k → Bool) (b : Bool), (∑ j : Fin (k + 1), bD K
   (Fin.snoc (α := fun _ => Bool) s b j) * z j) =
    (∑ j : Fin k, bD K (s j) * z j.castSucc) + bD K b * z (Fin.last k) := by
   intro s b; rw [Gg]; simp [Fin.snoc_castSucc,Fin.snoc_last]
  simp_rw [a]; simp only [bD,↓reduceIte,Bool.false_eq_true,u1,neg_one_mul,← v2]
  have c : 2⁻¹ * bG (fun s : Fin k → Bool => ‖(∑ j, bD K (s j) * z j.castSucc) + z (Fin.last k)‖ ^
   4) +
   2⁻¹ * bG (fun s : Fin k → Bool => ‖(∑ j, bD K (s j) * z j.castSucc) - z (Fin.last k)‖ ^ 4) ≤
   bG (fun s : Fin k → Bool => ‖∑ j, bD K (s j) * z j.castSucc‖ ^ 4 + 6 * ‖∑ j, bD K (s j) * z
     j.castSucc‖ ^ 2 * ‖z (Fin.last k)‖ ^ 2 +
     ‖z (Fin.last k)‖ ^ 4) := by
   simp only [bG]; have hq := fun s : Fin k → Bool => bS K (∑ j, bD K (s j) * z j.castSucc)
    (z (Fin.last k))
   rw [sM,sM,sM,sM,sM,← sA]; refine sL fun s _ => ?_
   have := gL (hq s) (by positivity : 0 ≤ ((2 : R) ^ k)⁻¹)
   linarith
  refine c.trans ?_
  rw [bJ,bJ,bI]; have d : bG (fun s : Fin k → Bool => 6 * ‖∑ j, bD K (s j) * z j.castSucc‖ ^ 2 * ‖z
   (Fin.last k)‖ ^ 2) =
   6 * (∑ j : Fin k, ‖z j.castSucc‖ ^ 2) * ‖z (Fin.last k)‖ ^ 2 := by
   rw [← bT K (fun j : Fin k => z j.castSucc)]; simp only [bG,sM,sN]
   exact sC rfl fun s _ => by ring
  rw [d,Gg]; have h1 := ih (fun j => z j.castSucc)
  have h2 : 0 ≤ ‖z (Fin.last k)‖ ^ 4 := by positivity
  nlinarith
private lemma bV (K : Type*) [RK K] {M : ℕ} (z : Fin M → K) : (sqrt 3)⁻¹ * sqrt
 (∑ j : Fin M, ‖z j‖ ^ 2) ≤ bG (fun s => ‖∑ j : Fin M, bD K (s j) * z j‖) := by
 let Z : (Fin M → Bool) → R := fun s => ‖∑ j : Fin M, bD K (s j) * z j‖
 have hZ : ∀ s, 0 ≤ Z s := fun _ => nN _; set S : R := ∑ j : Fin M, ‖z j‖ ^ 2; by_cases hS : S = 0
 · rw [hS,sqrt_zero,u3]; exact bM hZ
 have g : 0 < S := lt_of_le_of_ne (sG fun _ _ => v7 _) (Ne.symm hS)
 have k : (3 / 2 : R).HolderConjugate 3 := by rw [holderConjugate_iff]; norm_num
 have b := Real.inner_le_Lp_mul_Lq Finset.univ (fun s => (Z s) ^ (2 / 3 : R))
  (fun s => (Z s) ^ (4 / 3 : R)) k
 have e : (∑ s : Fin M → Bool, (Z s) ^ (2 / 3 : R) * (Z s) ^ (4 / 3 : R)) = (2 : R) ^ M * S := by
  have f : ∀ s, (Z s) ^ (2 / 3 : R) * (Z s) ^ (4 / 3 : R) = (Z s) ^ 2 := fun s => by
   rw [← Real.rpow_add' (hZ s) (by norm_num),show (2 / 3 : R) + 4 / 3 = (2 : ℕ) by norm_num,rC]
  simp_rw [f]; have h2 := bT K z
  dsimp [bG] at h2; change ((2 : R) ^ M)⁻¹ * (∑ s, Z s ^ 2) = S at h2
  exact (inv_mul_eq_iff_eq_mul₀ (by positivity)).mp h2
 have l : (∑ s : Fin M → Bool, |(Z s) ^ (2 / 3 : R)| ^ (3 / 2 : R)) = (2 : R) ^ M * bG Z := by
  have h1 : ∀ s, |(Z s) ^ (2 / 3 : R)| ^ (3 / 2 : R) = Z s := fun s => by
   rw [aN (rP (hZ s) _),← rM (hZ s)]; norm_num
  simp_rw [h1,bG]; field_simp
 have h : (∑ s : Fin M → Bool, |(Z s) ^ (4 / 3 : R)| ^ (3 : R)) ≤ (2 : R) ^ M * (3 * S ^ 2) := by
  have h1 : ∀ s, |(Z s) ^ (4 / 3 : R)| ^ (3 : R) = Z s ^ 4 := fun s => by
   rw [aN (rP (hZ s) _),← rM (hZ s),show (4 / 3 : R) * 3 = (4 : ℕ) by norm_num,rC]
  simp_rw [h1]; have h4 := bU K z
  dsimp [bG] at h4; change ((2 : R) ^ M)⁻¹ * (∑ s, Z s ^ 4) ≤ 3 * S ^ 2 at h4
  exact (inv_mul_le_iff₀ (by positivity)).mp h4
 rw [e,l] at b; have m : (2 : R) ^ M * S ≤
  ((2 : R) ^ M * bG Z) ^ ((3 / 2 : R)⁻¹) * ((2 : R) ^ M * (3 * S ^ 2)) ^ ((3 : R)⁻¹) :=
  by
   rw [v3,v3] at b; exact b.trans (gL (rL (sG fun _ _ => by positivity) h (by norm_num))
    (rP (gN (by positivity) (bM hZ)) _))
 have c : ((2 : R) ^ M * S) ^ (3 : ℕ) ≤ (((2 : R) ^ M * bG Z) ^ ((3 / 2 : R)⁻¹) *
   ((2 : R) ^ M * (3 * S ^ 2)) ^ ((3 : R)⁻¹)) ^ (3 : ℕ) :=
  A4 (by positivity) m 3
 have a : (((2 : R) ^ M * bG Z) ^ ((3 / 2 : R)⁻¹) * ((2 : R) ^ M * (3 * S ^ 2)) ^ ((3 : R)⁻¹)) ^
  (3 : ℕ) =
  ((2 : R) ^ M) ^ 3 * S ^ 2 * (3 * (bG Z) ^ 2) := by
  rw [mul_pow, ← rC ((_ : R) ^ ((3 / 2 : R)⁻¹)), ← rC ((_ : R) ^ ((3 : R)⁻¹)),
   ← rM (gN (by positivity) (bM hZ)),
   ← rM (by positivity),
   show (3 / 2 : R)⁻¹ * (3 : ℕ) = (2 : ℕ) by norm_num,
   show (3 : R)⁻¹ * (3 : ℕ) = 1 by norm_num,
   rC, j9]
  ring
 rw [a,show ((2 : R) ^ M * S) ^ 3 = ((2 : R) ^ M) ^ 3 * S ^ 2 * S by ring] at c
 have d : S ≤ 3 * (bG Z) ^ 2 :=
  le_of_mul_le_mul_left c (by positivity : 0 < ((2 : R) ^ M) ^ 3 * S ^ 2)
 have i : (sqrt 3)⁻¹ * sqrt S ≤ bG Z := by
  rw [inv_mul_le_iff₀ (by positivity), ← sqrt_sq (bM hZ), ← sqrt_mul
   (by norm_num : (0 : R) ≤ 3)]
  exact A1 d
 exact i
private lemma bX {X : Type*} [MS X] (u : Measure X) {M : ℕ} (a : Fin M → X → R)
 (h7 : ∀ r x, 0 ≤ a r x) (h6 : ∀ r, Ig (a r) u) :
 sqrt (∑ r : Fin M, (∫ x, a r x ∂u) ^ 2) ≤ ∫ x, sqrt (∑ r : Fin M, a r x ^ 2) ∂u := by
 set v : Fin M → R := fun r => ∫ x, a r x ∂u; set V : R := sqrt (∑ r, v r ^ 2); by_cases hV : V = 0
 · rw [hV]; exact y6 fun _ => A2 _
 have c : 0 < V := lt_of_le_of_ne (A2 _) (Ne.symm hV)
 have b : Ig (fun x => sqrt (∑ r, a r x ^ 2)) u := by
  refine Integrable.mono' (F8 Finset.univ fun r _ => h6 r)
   ((B5 Finset.univ fun r _ => ((h6 r).aestronglyMeasurable.pow 2)) |> fun h =>
     (Real.continuous_sqrt.comp_aestronglyMeasurable h))
   (aA _ fun x => ?_)
  rw [rN (A2 _)]; refine sqrt_le_iff.mpr ⟨sG fun r _ => h7 r x,?_⟩
  rw [sq,sN]; refine sL fun r hr => ?_; rw [sq]; exact gL
   (sO (fun j _ => h7 j x) hr) (h7 r x)
 have e : V ^ 2 ≤ V * ∫ x, sqrt (∑ r, a r x ^ 2) ∂u := by
  calc V ^ 2 = ∑ r, v r * ∫ x, a r x ∂u := by
        rw [sq_sqrt (sG fun _ _ => v7 _)]; exact sC rfl fun r _ => sq (v r)
    _ = ∫ x, (∑ r, v r * a r x) ∂u := by
        simp_rw [← iK]; exact (iJ Finset.univ fun r _ => (h6 r).const_mul (v r)).symm
    _ ≤ ∫ x, V * sqrt (∑ r, a r x ^ 2) ∂u := by
        refine y7 (F8 Finset.univ fun r _ => (h6 r).const_mul (v r)) (b.const_mul V) fun x => ?_
        have f := Gv Finset.univ v (fun r => a r x)
        have d : 0 ≤ V * sqrt (∑ r, a r x ^ 2) := by positivity
        by_cases hs : 0 ≤ ∑ r, v r * a r x
        · rw [← sqrt_sq hs, ← sqrt_sq d, mul_pow, sq_sqrt (sG fun _ _ => v7 _), sq_sqrt
           (sG fun _ _ => v7 _)]
          exact A1 f
        · linarith
    _ = V * ∫ x, sqrt (∑ r, a r x ^ 2) ∂u := iK V _
 exact le_of_mul_le_mul_left (by rwa [sq] at e) c
private noncomputable def bY {K : Type*} [NG K] (p d : R) (g : R → K) : R8 := ∫⁻ t in Ioo (0 : R) d,
 ofReal (t ^ (1 / p - 1)) * dR uI g t
private lemma bZ (p d : R) {K : Type*} [NG K] (g : R → K) : bY p d g ≤ eN uI p 1 g := by
 rw [bY,aj]; exact q1 A9
private lemma b0 {K : Type*} [NG K] (p d : R) {g1 g2 : R → K} (h : g1 =ᵐ[uI] g2) :
 bY p d g1 = bY p d g2 := by
 simp only [bY,ac h]
private lemma b1 {K : Type*} [NG K] (p : R) {d : R} (_hδ : 0 ≤ d) (g : R → K) {E : Set R}
 (hμE : uI E ≤ ofReal d) :
 eN uI p 1 (E.indicator g) ≤ bY p d g := by
 rw [aj,bY,← lI mG,← lI mO]; refine lM fun t => ?_; by_cases ht : 0 < t
 · rw [iM (mem_Ioi.mpr ht)]
   by_cases a : t < d
   · rw [iM (mem_Ioo.mpr ⟨ht,a⟩)]
     exact F5 (ad (aA _ fun x => C1 (s := E) g x) t) _
   · have h0 : dR uI (E.indicator g) t = 0 := by
      rw [dR]; refine nonpos_iff_eq_zero.mp (sInf_le (pM.mpr ?_))
      have b : {x : R | (0 : R8) < (‖E.indicator g x‖₊ : R8)} ⊆ E := fun x hx => by
       have c : (0 : R8) < (‖E.indicator g x‖₊ : R8) := pM.mp hx; by_contra e; simp [e] at c
      exact (mM b).trans (hμE.trans (oL (E4.mp a)))
     rw [h0,u3]; exact bot_le
 · simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : R) from ht)]
private lemma b2 {K : Type*} [RK K] {p d : R} (hp : 1 ≤ p) (hδ : 0 < d) {g : R → K}
 (hg : AEMeasurable g uI) :
 eN uI p 1 g ≤ bY p d g + ofReal (d ^ (1 / p - 1)) * ∫⁻ t, (‖g t‖₊ : R8) ∂uI := by
 have a : Ioi (0 : R) = Ioo 0 d ∪ Ici d := (Ioo_union_Ici_eq_Ioi hδ).symm; rw [aj, a,
  lintegral_union measurableSet_Ici (dL.mpr fun t h1 h2 => E4.mpr h2 h1.2)]
 refine u9 v9 ?_
 calc (∫⁻ t in Ici d, ofReal (t ^ (1 / p - 1)) * dR uI g t)
   ≤ ∫⁻ t in Ici d, ofReal (d ^ (1 / p - 1)) * dR uI g t := by
       refine q2 measurableSet_Ici fun t ht => mul_le_mul_left ?_ _
       refine oL ?_
       exact Gi hδ ht
        (sub_nonpos.mpr ((v5 (z1.trans_le hp)).mpr hp))
   _ = ofReal (d ^ (1 / p - 1)) * ∫⁻ t in Ici d, dR uI g t := lJ _ (ab _ _)
   _ ≤ ofReal (d ^ (1 / p - 1)) * ∫⁻ t in Ioi (0 : R), dR uI g t := F5
       (q1 fun t (ht : d ≤ t) => hδ.trans_le ht) _
   _ = ofReal (d ^ (1 / p - 1)) * ∫⁻ t, (‖g t‖₊ : R8) ∂uI := by
       congr 1; have h1 := (bi uI hg).trans
        (aj uI 1 g)
       simpa using h1.symm
private lemma b3 {K : Type*} [RK K] {p : R} [Fact (1 ≤ p)] (g : bf K p) :
 Tendsto (fun n : ℕ => (bY p (((n : R) + 1)⁻¹) (g.1 : R → K)).toReal) atTop (𝓝 0) := by
 have c : IntegrableOn (fun t : R => (ofReal (t ^ (1 / p - 1)) * dR uI (g.1 : R → K) t).toReal)
  (Ioi 0) volume := by
  refine ⟨((E7.pow_const _).ennreal_ofReal.mul (ab _ _)).ennreal_toReal.aestronglyMeasurable, ?_⟩
  rw [fB]; have b := g.2; rw [aj] at b; refine lX (lM fun t => ?_) b
  rw [Real.enorm_of_nonneg tN]; exact ENNReal.ofReal_toReal_le
 have f : ∀ t ∈ Ioi (0 : R), Tendsto (fun n : ℕ => (Ioo (0 : R) (((n : R) + 1)⁻¹)).indicator
   (fun s => (ofReal (s ^ (1 / p - 1)) * dR uI (g.1 : R → K) s).toReal) t)
  atTop (𝓝 0) := by
  intro t ht; obtain ⟨N,hN⟩ := q8 (mem_Ioi.mp ht)
  rw [v3] at hN; refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,fun n hn => ?_⟩)
  refine (F7 (s := Ioo (0 : R) (((n : R) + 1)⁻¹)) (fun d => ?_)
   (fun s => (ofReal (s ^ (1 / p - 1)) * dR uI (g.1 : R → K) s).toReal)).symm
  have h : ((n : R) + 1)⁻¹ ≤ ((N : R) + 1)⁻¹ :=
   inv_anti₀ (by positivity) (by linarith [show (N : R) ≤ n from Nat.cast_le.mpr hn])
  have e : ((N : R) + 1)⁻¹ < t := by simpa [one_div] using hN
  exact E4.mpr h (e.trans d.2)
 have a := tendsto_integral_of_dominated_convergence (fun s => (ofReal (s ^ (1 / p - 1)) * dR uI
   (g.1 : R → K) s).toReal)
  (fun n => (((E7.pow_const _).ennreal_ofReal.mul (ab _ _)).ennreal_toReal.indicator
   mO).aestronglyMeasurable)
  c
  (fun n => j8 fun s => by
   rw [rN (indicator_nonneg (fun _ _ => tN) s)]; exact indicator_le_self' (fun _ _ => tN) s)
  ((aR mG).mono f)
 simp only [integral_zero] at a; refine a.congr fun n => ?_
 rw [setIntegral_indicator mO, inter_eq_self_of_subset_right A9, bY, integral_toReal
  (((E7.pow_const _).ennreal_ofReal.mul (ab _ _)).aemeasurable)
   (ae_lt_top' (((E7.pow_const _).ennreal_ofReal.mul
  (ab _ _)).aemeasurable) ((bZ p _ _).trans_lt g.2).ne)]
 rfl
private lemma b4 {K : Type*} [RK K] {p d : R} (h6 : 1 < p) (hδ : 0 < d) (g1 g2 : bf K p) :
 bY p d ((g1.1 : R → K) + (g2.1 : R → K)) ≤ bY p d (g1.1 : R → K) + bY p d (g2.1 : R → K) := by
 have l : 0 < p := z1.trans h6; have hβ : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one l).mpr h6)
 have A : ∀ t ∈ Ioo (0 : R) d, ofReal (t ^ (1 / p - 1)) = ofReal (d ^ (1 / p - 1)) + ofReal
   (1 - 1 / p) * ∫⁻ a in Ioo t d, ofReal (a ^ (1 / p - 2)) := by
  intro t ⟨ht,j⟩; have k : ∀ x ∈ Icc t d,
   HasDerivAt (fun u : R => -(u ^ (1 / p - 1)) / (1 - 1 / p)) (x ^ (1 / p - 2)) x := by
   intro x hx; have i : 0 < x := ht.trans_le hx.1
   have hd := ((Real.hasDerivAt_rpow_const (x := x) (p := 1 / p - 1) (Or.inl i.ne')).neg).div_const
    (1 - 1 / p)
   have n : -((1 / p - 1) * x ^ ((1 / p - 1) - 1)) / (1 - 1 / p) = x ^ (1 / p - 2) := by
    have r : (1 / p - 1 : R) - 1 = 1 / p - 2 := by ring
    have y : -(1 / p - 1 : R) = 1 - 1 / p := by ring
    rw [r,← neg_mul,y,mul_div_cancel_left₀ _ hβ.ne']
   rwa [n] at hd
  have m : IntervalIntegrable (fun a : R => a ^ (1 / p - 2)) volume t d :=
   (ContinuousOn.intervalIntegrable fun x hx => by
    rw [uIcc_of_le j.le] at hx; exact ContinuousAt.continuousWithinAt
     (Real.continuousAt_rpow_const _ _ (Or.inl (ht.trans_le hx.1).ne')))
  have w : (∫ a in Ioo t d, a ^ (1 / p - 2)) =
   (t ^ (1 / p - 1) - d ^ (1 / p - 1)) / (1 - 1 / p) := by
   rw [← integral_Ioc_eq_integral_Ioo, ← D0 j.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
     (fun x hx => k x (by rwa [uIcc_of_le j.le] at hx)) m]
   ring
  have z : ∀ᵐ a ∂(volume.restrict (Ioo t d)), 0 ≤ a ^ (1 / p - 2) := (aR mO).mono
   fun a ha => rP (ht.trans ha.1).le _
  rw [← lO (m.1.mono_set Ioo_subset_Ioc_self) z, w, ← oM hβ.le, H6 _ hβ.ne',
   ← oA (by positivity)
    (I3.mpr (Gi ht j.le (by linarith))),
   add_sub_cancel]
 have e : ∀ u : R → K, bY p d u = ofReal (d ^ (1 / p - 1)) * (∫⁻ t in Ioo (0 : R) d, dR uI u t) +
   ofReal (1 - 1 / p) * ∫⁻ a in Ioo (0 : R) d, ofReal (a ^ (1 / p - 2)) *
     (∫⁻ t in Ioo (0 : R) a, dR uI u t) := by
  intro u; rw [bY, lG mO fun t ht => by rw [A t ht,add_mul]]
  rw [lintegral_add_left (f := fun t => ofReal (d ^ (1 / p - 1)) * dR uI u t) (mK.mul (ab _ _)),
   lJ _ (ab _ _)]
  congr 1; have B : (∫⁻ t in Ioo (0 : R) d, ofReal (1 - 1 / p) * (∫⁻ a in Ioo t d, ofReal
   (a ^ (1 / p - 2))) * dR uI u t) =
   ofReal (1 - 1 / p) * ∫⁻ t in Ioo (0 : R) d, ∫⁻ a in Ioo (0 : R) d,
    if t < a then ofReal (a ^ (1 / p - 2)) * dR uI u t else 0 := by
   rw [← lJ _ (by
    exact Measurable.lintegral_prod_right' (ν := volume.restrict (Ioo (0 : R) d))
     (f := fun q : R × R => if q.1 < q.2 then ofReal (q.2 ^ (1 / p - 2)) * dR uI u q.1 else 0)
     (Measurable.ite (mV m1 m2) (((m2.pow_const _).ennreal_ofReal).mul ((ab _ _).comp m1)) mK))]
   refine lG mO fun t ht => ?_
   rw [u4]; congr 1; rw [← lintegral_mul_const (f := fun a : R => ofReal (a ^ (1 / p - 2))) _
    ((E7.pow_const _).ennreal_ofReal),
    ← lI mO, ← lI mO]
   refine lC fun a => ?_
   by_cases b : t < a
   · by_cases o : a < d
     · simp [ht.1.trans b,b,o]
     · simp [o]
   · rw [F7 (fun h : a ∈ Ioo t d => b h.1)]
     by_cases ha : a ∈ Ioo (0 : R) d <;> simp [ha,b]
  rw [B]; congr 1; rw [q3 (Measurable.ite (mV m1 m2)
   (((m2.pow_const _).ennreal_ofReal).mul ((ab _ _).comp m1))
   mK).aemeasurable]
  refine lG mO fun a ha => ?_
  rw [← lJ _ (ab _ _),← lI mO,← lI mO]; refine lC fun t => ?_; by_cases ht : 0 < t
  · by_cases b : t < a
    · simp [ht,b,b.trans ha.2]
    · simp [b]
  · simp [ht]
 have c : ∀ g : bf K p, ∀ s : R, 0 < s → uI {x : R | ofReal s < (‖(g.1 : R → K) x‖₊ : R8)} ≠ ⊤ :=
  fun _ _ _ => mT _ _
 rw [e,e,e]; have h1 := ay uI g1.1.aemeasurable
  g2.1.aemeasurable (c g1) (c g2) hδ
 have h2 : (∫⁻ a in Ioo (0 : R) d, ofReal (a ^ (1 / p - 2)) * (∫⁻ t in Ioo (0 : R) a, dR uI
   ((g1.1 : R → K) + (g2.1 : R → K)) t)) ≤
  (∫⁻ a in Ioo (0 : R) d, ofReal (a ^ (1 / p - 2)) *
   (∫⁻ t in Ioo (0 : R) a, dR uI (g1.1 : R → K) t)) +
  (∫⁻ a in Ioo (0 : R) d, ofReal (a ^ (1 / p - 2)) *
   (∫⁻ t in Ioo (0 : R) a, dR uI (g2.1 : R → K) t)) := by
  rw [← lintegral_add_left' (by
   refine (((E7.pow_const _).ennreal_ofReal).mul ?_).aemeasurable
   have C : Mb fun a : R => ∫⁻ t in Ioi (0 : R), if t < a then dR uI (g1.1 : R → K) t else 0 :=
    Measurable.lintegral_prod_right' (Measurable.ite (mV m2 m1) ((ab _ _).comp m2) mK)
   have n : ∀ v : R → K, (fun a : R => ∫⁻ t in Ioo (0 : R) a, dR uI v t) =
    fun a : R => ∫⁻ t in Ioi (0 : R), if t < a then dR uI v t else 0 := fun v => by
    funext a
    rw [← lI mG,← lI mO]; exact lC fun t => by
     by_cases ht : 0 < t <;> by_cases b : t < a <;> simp [ht,b]
   rwa [n _])]
  refine setLIntegral_mono_ae' mO (aA _ fun a ha => ?_)
  rw [← mul_add]; exact F5 (ay uI g1.1.aemeasurable g2.1.aemeasurable (c g1) (c g2) ha.1) _
 calc _ ≤ ofReal (d ^ (1 / p - 1)) * (_ + _) + ofReal (1 - 1 / p) * (_ + _) :=
       u9 (F5 h1 _) (F5 h2 _)
   _ = _ := by simp only [mul_add,add_assoc,add_left_comm]
private lemma b5 {K : Type*} [RK K] {p d : R} [Fact (1 ≤ p)] (h6 : 1 < p) (hδ : 0 < d)
 (g1 g2 : bf K p) :
 |(bY p d (g1.1 : R → K)).toReal - (bY p d (g2.1 : R → K)).toReal| ≤ ‖g1 - g2‖ := by
 have a : ∀ u v : bf K p, (bY p d (u.1 : R → K)).toReal -
   (bY p d (v.1 : R → K)).toReal ≤ ‖u - v‖ := by
  intro u v; have c : (u.1 : R → K) =ᵐ[uI] ((u - v).1 : R → K) + (v.1 : R → K) := by
   have b : (u - v).1 = u.1 - v.1 := (v2 u.1 v.1).symm
   filter_upwards [Gh u.1 v.1] with t ht
   rw [pA,b,ht,Pi.sub_apply,sub_add_cancel]
  have e : bY p d (u.1 : R → K) ≤ eN uI p 1 ((u - v).1 : R → K) + bY p d (v.1 : R → K) := by
   rw [b0 p d c]; exact (b4 h6 hδ (u - v) v).trans
    (add_le_add_left (bZ p d _) _)
  have f := tM (j2.mpr ⟨(u - v).2.ne,((bZ p d _).trans_lt v.2).ne⟩) e
  rw [tA (u - v).2.ne ((bZ p d _).trans_lt v.2).ne,← LS.nd] at f; linarith
 rw [abs_le]; refine ⟨by linarith [y4 g1 g2 ▸ a g2 g1],a g1 g2⟩
private lemma b6 {X d b q : R} (hα0 : 0 < X) (hα1 : X ≤ 1) (hd : 0 ≤ d) (hb : 0 ≤ b) (hbη : b ≤ q) :
 (d + q) ^ X - q ^ X ≤ (d + b) ^ X - b ^ X := by
 rcases C5 hd with rfl | m
 · simp
 rcases C5 hbη with rfl | h
 · exact v9
 let g : R → R := fun x => (d + x) ^ X - x ^ X; have i : ContinuousOn g (Icc b q) :=
  ((continuous_const.add continuous_id).continuousOn.rpow_const fun _ _ => Or.inr hα0.le).sub
   (continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hα0.le)
 have e : ∀ x ∈ Ioo b q, HasDerivAt g (X * (d + x) ^ (X - 1) - X * x ^ (X - 1)) x := by
  intro x hx; have f : 0 < x := hb.trans_lt hx.1
  have h1 := ((hasDerivAt_id x).const_add d).rpow_const (p := X) (Or.inl (by dsimp; linarith))
  have h2 := Real.hasDerivAt_rpow_const (x := x) (p := X) (Or.inl f.ne')
  have h3 := h1.sub h2; simp only [id_eq,u1] at h3; exact h3
 obtain ⟨c,hc,a⟩ := exists_deriv_eq_slope g h i
  (fun x hx => (e x hx).differentiableAt.differentiableWithinAt)
 rw [(e c hc).deriv] at a; have l : X * (d + c) ^ (X - 1) - X * c ^ (X - 1) ≤ 0 := sub_nonpos.mpr
  (gL (Gi (hb.trans_lt hc.1) (by linarith) (by linarith)) hα0.le)
 have k : (g q - g b) / (q - b) ≤ 0 := a ▸ l; have j : g q - g b ≤ 0 := by
  have := gR k (sub_pos.mpr h).le; rwa [div_mul_cancel₀ _ (sub_pos.mpr h).ne',zero_mul] at this
 dsimp [g] at j; linarith
private lemma b7 {K : Type*} [RK K] {p : R} (h6 : 1 < p) [Fact (1 ≤ p)] (g : bf K p) {d : R}
 (hδ : 0 < d) (_hδ1 : d < 1) :
 ∃ E : Set R, MT E ∧ uI E ≤ ofReal (sqrt d) ∧ (bY p d (g.1 : R → K)).toReal ≤
  (eN uI p 1 (E.indicator (g.1 : R → K))).toReal + d ^ (1 / (2 * p)) * ‖g‖ := by
 have a : 0 < p := z1.trans h6; set r := dR uI (g.1 : R → K) (sqrt d)
 set gm := g.1.aemeasurable.mk (g.1 : R → K); set E : Set R := {t : R | r < (‖gm t‖₊ : R8)}
 have A : MT E := mV mK g.1.aemeasurable.measurable_mk.nnnorm.coe_nnreal_ennreal
 have o : E.indicator (g.1 : R → K) =ᵐ[uI] E.indicator gm :=
  g.1.aemeasurable.ae_eq_mk.mono fun t ht => by by_cases h : t ∈ E <;> simp [h,gm,ht]
 have m : uI E ≤ ofReal (sqrt d) := by
  have j : r = dR uI gm (sqrt d) := by exact congrFun (ac g.1.aemeasurable.ae_eq_mk) (sqrt d)
  rw [show E = {t : R | dR uI gm (sqrt d) < (‖gm t‖₊ : R8)} by rw [← j]]
  exact bk uI gm (sqrt_pos.mpr hδ)
 refine ⟨E,A,m,?_⟩
 have f : r ≠ ⊤ := by
  have b := bj uI a (g.1 : R → K) (sqrt_pos.mpr hδ)
  intro l; rw [show dR uI (g.1 : R → K) (sqrt d) = ⊤ from
   l, G4 (oP.mpr (by positivity)).ne'] at b
  exact g.2.ne (top_unique b)
 have G : ∀ t ∈ Ioo (0 : R) d, dR uI (g.1 : R → K) t ≤ dR uI (E.indicator (g.1 : R → K)) t + r := by
  intro t ht; rw [ac g.1.aemeasurable.ae_eq_mk,ac o]; by_cases k : r < dR uI gm t
  · have B : dR uI (E.indicator gm) t = dR uI gm t := by
     refine v8
      (ad (aA _ fun x => by
       by_cases hx : x ∈ E
       · rw [iM hx gm]
       · rw [F7 hx gm,y2]; exact nN _) t)
      (le_sInf fun s hs => ?_)
     have v : uI {x : R | s < (‖E.indicator gm x‖₊ : R8)} ≤ ENNReal.ofReal t := pM.mp hs
     rcases lt_or_ge r s with D | F
     · have w : {x : R | s < (‖gm x‖₊ : R8)} = {x : R | s < (‖E.indicator gm x‖₊ : R8)} := by
        ext x; simp only [pM]
        refine ⟨fun hx => ?_, fun hx => lY hx (by
         exact_mod_cast C1 (s := E) gm x)⟩
        have z : x ∈ E := pM.mpr (D.trans hx); rwa [iM z]
       exact sInf_le (pM.mpr (w ▸ v))
     · refine False.elim (not_le.mpr k (sInf_le (pM.mpr (le_trans ?_ v))))
       refine mM fun x (hx : r < (‖gm x‖₊ : R8)) => ?_
       change s < (‖E.indicator gm x‖₊ : R8); rw [iM (show x ∈ E from hx) gm]; exact lX F hx
    exact B ▸ le_self_add
  · exact (E4.mp k).trans le_add_self
 have i : bY p d (g.1 : R → K) ≤ eN uI p 1 (E.indicator (g.1 : R → K)) +
   ofReal (p * d ^ (1 / p)) * r := by
  calc bY p d (g.1 : R → K)
    ≤ ∫⁻ t in Ioo (0 : R) d, ofReal (t ^ (1 / p - 1)) * (dR uI (E.indicator (g.1 : R → K)) t + r) :=
        q2 mO fun t ht => F5 (G t ht) _
    _ = bY p d (E.indicator (g.1 : R → K)) +
        (∫⁻ t in Ioo (0 : R) d, ofReal (t ^ (1 / p - 1))) * r := by
        have u : Mb fun t : R => ofReal (t ^ (1 / p - 1)) := (E7.pow_const _).ennreal_ofReal
        have C : Mb fun t : R => ofReal (t ^ (1 / p - 1)) * dR uI (E.indicator (g.1 : R → K)) t :=
         u.mul (ab _ _)
        have H : (∫⁻ t in Ioo (0 : R) d, ofReal (t ^ (1 / p - 1)) *
         (dR uI (E.indicator (g.1 : R → K)) t + r)) =
         ∫⁻ t in Ioo (0 : R) d, (ofReal (t ^ (1 / p - 1)) * dR uI (E.indicator (g.1 : R → K)) t +
          ofReal (t ^ (1 / p - 1)) * r) :=
         lC fun t => mul_add _ _ _
        exact H.trans ((lintegral_add_left C _).trans
         (congrArg₂ (· + ·) rfl (lintegral_mul_const r u)))
    _ ≤ eN uI p 1 (E.indicator (g.1 : R → K)) + ofReal (p * d ^ (1 / p)) * r :=
        u9 (bZ p d _) (by rw [bh a hδ])
 have b : (ofReal (p * d ^ (1 / p)) * r).toReal ≤ d ^ (1 / (2 * p)) * ‖g‖ := by
  have hm := bj uI a (g.1 : R → K) (sqrt_pos.mpr hδ)
  have y := tM g.2.ne hm; rw [tU,tO (by positivity),← LS.nd] at y
  rw [tU,tO (by positivity)]
  have q : d ^ (1 / p) = d ^ (1 / (2 * p)) * (sqrt d) ^ (1 / p) := by
   rw [rQ,← rM hδ.le,← rA hδ]; congr 1; field_simp; ring
  rw [q, show p * (d ^ (1 / (2 * p)) * sqrt d ^ (1 / p)) * r.toReal =
   d ^ (1 / (2 * p)) * (p * sqrt d ^ (1 / p) * r.toReal) by ring]
  exact gL y (by positivity)
 have c : eN uI p 1 (E.indicator (g.1 : R → K)) ≠ ⊤ := nT g.2.ne
   (al p (aA _ fun x => C1 (s := E) _ x))
 have e : ofReal (p * d ^ (1 / p)) * r ≠ ⊤ := eM ENNReal.ofReal_ne_top f
 have n := tM (j2.mpr ⟨c,e⟩) i; rw [tA c e] at n; exact n.trans (u8 b _)
private lemma b8 {Q : Type*} [RK Q] {p : R} (h6 : 1 < p) [Fact (1 ≤ p)] {m : ℕ} (v : Fin m → bf Q p)
 (Ev : Fin m → Set R) (a : Fin m → R)
 (h7 : ∀ r, MT (Ev r))
 (hEμ : ∀ r, uI (Ev r) ≤ ofReal (a r))
 (ha : ∀ r, 0 < a r) :
 let q : Fin m → R := fun r => ∑ l : Fin m, if r < l then a l else 0
 (∑ r : Fin m, (ofReal p * ∫⁻ s in Ioi (0 : R), ofReal ((max (uI (Ev r ∩ {t : R | ofReal s <
   (‖((v r).1 : R → Q) t‖₊ : R8)})).toReal (q r)) ^ (1 / p) -
   (q r) ^ (1 / p))).toReal) ≤
  bG (fun o : Fin m → Bool => ‖∑ r : Fin m, bD Q (o r) • v r‖) := by
 classical
 intro q; have e : 0 < p := z1.trans h6
 have c : 0 < 1 / p := oD.mpr e; have k4 : 1 / p < 1 := (div_lt_one e).mpr h6
 have z : ∀ r : Fin m, 0 ≤ q r := fun r =>
  sG fun l _ => by by_cases h : r < l <;> simp [h,(ha l).le]
 let ψ : R → R → R := fun d q => (max d q) ^ (1 / p) - q ^ (1 / p)
 have N : ∀ d q, 0 ≤ q → 0 ≤ ψ d q := fun d q hη => I3.mpr (rL hη (x1 d q) c.le)
 have i : ∀ {d d' q b : R}, 0 ≤ d' → 0 ≤ b → b ≤ q → d - q ≤ d' →
  ψ d q ≤ (d' + b) ^ (1 / p) - b ^ (1 / p) := by
  intro d d' q b G hb X ki; refine (sub_le_sub_right (rL ((hb.trans X).trans (x1 d q))
   (max_le (by linarith) (by linarith)) c.le) _).trans
   (b6 c k4.le G hb X)
 let psiInt : (R → Q) → Set R → R → R := fun g E q => (ofReal p * ∫⁻ s in Ioi (0 : R), ofReal
   (ψ (uI (E ∩ {t : R | ofReal s < (‖g t‖₊ : R8)})).toReal q)).toReal
 let A : Fin m → Set R := fun r => Ev r \ ⋃ (l : Fin m) (_ : r < l), Ev l
 have k5 : ∀ r, MT (A r) := fun r => (h7 r).diff
   (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => h7 l)
 have T : Pairwise fun r1 r2 => Disjoint (A r1) (A r2) := fun r1 r2 Z => by
  rcases lt_or_gt_of_ne Z with k8 | k6
  · exact dL.mpr fun t w x => w.2 (mem_iUnion₂.mpr ⟨r2,k8,x.1⟩)
  · exact dL.mpr fun t w x => x.2 (mem_iUnion₂.mpr ⟨r1,k6,w.1⟩)
 set H : R → R := fun t => bG fun o : Fin m → Bool => ‖∑ r : Fin m, bD Q (o r) • ((v r).1 : R → Q)
  t‖
 have hI : ∀ r : Fin m, ∀ t ∈ A r, ‖((v r).1 : R → Q) t‖ ≤ H t := fun r t _ => bQ Q
  (fun j => ((v j).1 : R → Q) t) r
 have ho : (eN uI p 1 H).toReal ≤ bG (fun o : Fin m → Bool => ‖∑ r : Fin m, bD Q (o r) • v r‖) := by
  have n : ∀ (S : Finset (Fin m → Bool)), eN uI p 1
    (fun t => ∑ o ∈ S, ‖∑ r : Fin m, bD Q (o r) • ((v r).1 : R → Q) t‖) ≤
   ∑ o ∈ S, ofReal ‖∑ r : Fin m, bD Q (o r) • v r‖ := by
   intro S
   classical
   induction S using Finset.induction_on with
   | empty =>
    simp_rw [sY]; exact (am (K := R) uI p).le
   | @insert σ0 S Y ih =>
    have kh : (fun t => ∑ o ∈ insert σ0 S, ‖∑ r : Fin m, bD Q (o r) • ((v r).1 : R → Q) t‖) =
     fun t => ‖∑ r : Fin m, bD Q (σ0 r) • ((v r).1 : R → Q) t‖ +
      ∑ o ∈ S, ‖∑ r : Fin m, bD Q (o r) • ((v r).1 : R → Q) t‖ :=
     funext fun _ => sI Y
    rw [kh,sI Y]; have h1 := az (K := R) uI h6.le
     (B4 Finset.univ fun r _ => (v r).1.aemeasurable.const_smul (bD Q (σ0 r))).norm
     (B4 S fun o _ => (B4 Finset.univ fun r _ => (v r).1.aemeasurable.const_smul (bD Q (o r))).norm)
    have V : eN uI p 1 (fun t => ‖∑ r : Fin m, bD Q (σ0 r) • ((v r).1 : R → Q) t‖) =
     ofReal ‖∑ r : Fin m, bD Q (σ0 r) • v r‖ := by
     rw [LS.on]; have k2 : ((∑ r : Fin m, bD Q (σ0 r) • v r).1 : R → Q) =ᵐ[uI]
      fun t => ∑ r : Fin m, bD Q (σ0 r) • ((v r).1 : R → Q) t := by
      have L : ∀ (F : Finset (Fin m)), ((∑ r ∈ F, bD Q (σ0 r) • v r).1 : R → Q) =ᵐ[uI]
        fun t => ∑ r ∈ F, bD Q (σ0 r) • ((v r).1 : R → Q) t := fun F => by
       induction F using Finset.induction_on with
       | empty => simp_rw [sY]; exact D4
       | @insert j F hj ihF =>
        rw [sI hj]; filter_upwards [aB (bD Q (σ0 j) • v j).1 (∑ r ∈ F, bD Q (σ0 r) • v r).1,
         aS (bD Q (σ0 j)) (v j).1, ihF] with t ha hs hf
        rw [sI hj]; exact ha.trans (congrArg₂ (· + ·) hs hf)
      exact L Finset.univ
     rw [ak p 1 k2]; exact v8 (al p (aA _ fun t => by simp))
      (al p (aA _ fun t => by simp))
    exact h1.trans (u9 (v0 V) ih)
  have D : eN uI p 1 H ≤ ofReal (bG fun o => ‖∑ r : Fin m, bD Q (o r) • v r‖) := by
   have ke := ap uI p (((2 : R) ^ m)⁻¹ : R)
    (fun t => ∑ o : Fin m → Bool, ‖∑ r : Fin m, bD Q (o r) • ((v r).1 : R → Q) t‖)
   have O : H = (((2 : R) ^ m)⁻¹ : R) • (fun t => ∑ o : Fin m → Bool, ‖∑ r : Fin m,
     bD Q (o r) • ((v r).1 : R → Q) t‖) := rfl
   rw [O,ke,bG,oM (by positivity),q0 fun _ _ => nN _,← oC,x0,rN (by positivity)]
   exact F5 (n Finset.univ) _
  have B := tM oF D; rwa [tO (bM fun _ => nN _)] at B
 have k1 : ∀ (d : Fin m → R), (∀ r, 0 ≤ d r) →
  (∑ r : Fin m, ((d r + ∑ l : Fin m, if r < l then d l else 0) ^ (1 / p) -
   (∑ l : Fin m, if r < l then d l else 0) ^ (1 / p))) =
   (∑ r : Fin m, d r) ^ (1 / p) := by
  clear * - c; intro d hd; have L : ∀ k : ℕ, ∀ u : Fin k → R, (∀ r, 0 ≤ u r) →
   (∑ r : Fin k, ((u r + ∑ l : Fin k, if r < l then u l else 0) ^ (1 / p) -
    (∑ l : Fin k, if r < l then u l else 0) ^ (1 / p))) =
    (∑ r : Fin k, u r) ^ (1 / p) := by
   intro k; induction k with
   | zero =>
    intro _; have ka : p⁻¹ ≠ 0 := by simpa [one_div] using c.ne'
    simp [Real.zero_rpow ka]
   | succ k ih =>
    intro u hu; rw [Gr]
    have h0 : (∑ l : Fin (k + 1), if (0 : Fin (k + 1)) < l then u l else 0) =
     ∑ j : Fin k, u j.succ := by
     rw [Gr]; simp [Fin.succ_pos]
    have hD : ∀ j : Fin k, (∑ l : Fin (k + 1), if j.succ < l then u l else 0) =
      ∑ l : Fin k, if j < l then u l.succ else 0 := fun j => by
     rw [Gr]; simp [Fin.succ_lt_succ_iff]
    simp_rw [h0,hD,ih (fun j => u j.succ) (fun j => hu j.succ),Gr (f := u)]; ring
  exact L m d hd
 have kb : ∀ s ∈ Ioi (0 : R), (∑ r : Fin m, ofReal
   (ψ (uI (Ev r ∩ {t : R | ofReal s < (‖((v r).1 : R → Q) t‖₊ : R8)})).toReal (q r))) ≤
  uI {t : R | ofReal s < (‖H t‖₊ : R8)} ^ (1 / p) := by
  intro s _; let d' : Fin m → R := fun r =>
   (uI (A r ∩ {t : R | ofReal s < (‖((v r).1 : R → Q) t‖₊ : R8)})).toReal
  have P : ∀ r, d' r ≤ a r := fun r => by
   have h1 : uI (A r ∩ {t : R | ofReal s < (‖((v r).1 : R → Q) t‖₊ : R8)}) ≤ ofReal (a r) :=
    (mM (inter_subset_left.trans sdiff_subset)).trans (hEμ r)
   have h2 := tM oF h1; rwa [tO (ha r).le] at h2
  have M : ∀ r, (uI (Ev r ∩ {t : R | ofReal s < (‖((v r).1 : R → Q) t‖₊ : R8)})).toReal - q r ≤
   d' r := fun r => by
   set U : Set R := ⋃ (l : Fin m) (_ : r < l), Ev l; have h9 : (uI U).toReal ≤ q r := by
    have h1 : uI U ≤ ofReal (q r) := by
     calc uI U
       ≤ ∑ l : Fin m, uI (⋃ (_ : r < l), Ev l) := q6 uI _
       _ = ∑ l : Fin m, if r < l then uI (Ev l) else 0 :=
           sC rfl fun l _ => by by_cases h : r < l <;> simp [h]
       _ ≤ ∑ l : Fin m, ofReal (if r < l then a l else 0) := sL fun l _ => by
            split_ifs
            · exact (hEμ l)
            · simp
       _ = ofReal (q r) := (q0 fun l _ => by
            by_cases h : r < l <;> simp [h,(ha l).le]).symm
    simpa [ENNReal.toReal_ofReal (z r)] using tM oF h1
   have k3 : Ev r ∩ {t : R | ofReal s < (‖((v r).1 : R → Q) t‖₊ : R8)} ⊆
    (A r ∩ {t : R | ofReal s < (‖((v r).1 : R → Q) t‖₊ : R8)}) ∪
     ⋃ (l : Fin m) (_ : r < l), Ev l := by
    intro t ⟨kf,k9⟩; by_cases k0 : t ∈ ⋃ (l : Fin m) (_ : r < l), Ev l
    · exact Or.inr k0
    · exact Or.inl ⟨⟨kf,k0⟩, k9⟩
   have kc : uI (Ev r ∩ {t : R | ofReal s < (‖((v r).1 : R → Q) t‖₊ : R8)}) ≤ uI
    (A r ∩ {t : R | ofReal s < (‖((v r).1 : R → Q) t‖₊ : R8)}) +
    uI U :=
    (mM k3).trans (measure_union_le _ _)
   have B := (tM (j2.mpr ⟨mT _ _,mT _ _⟩) kc).trans_eq (tA (mT _ _) (mT _ _))
   exact sub_le_iff_le_add.mpr (B.trans (u8 h9 (d' r)))
  rw [← q0 fun r _ => N _ _ (z r)]; have C : (∑ r : Fin m, ψ (uI (Ev r ∩
   {t : R | ofReal s < (‖((v r).1 : R → Q) t‖₊ : R8)})).toReal (q r)) ≤
   (∑ r : Fin m, d' r) ^ (1 / p) := by
   rw [← k1 d' (fun _ => tN)]; refine sL fun r _ => i tN
    (sG fun _ _ => by split_ifs <;> positivity)
    (sL fun l _ => by split_ifs; exacts [P l, v9])
    (M r)
  refine (oL C).trans ?_
  rw [← oW (sG fun _ _ => tN) c.le]; refine eR ?_ c.le
  rw [q0 fun _ _ => tN, show (∑ r : Fin m, ofReal (d' r)) = ∑ r : Fin m, uI
    (A r ∩ {t : R | ofReal s < (‖((v r).1 : R → Q) t‖₊ : R8)}) from
    sC rfl fun r _ => oT (mT _ _)]
  have k7 : ∀ r, NullMeasurableSet (A r ∩ {t : R | ofReal s < (‖((v r).1 : R → Q) t‖₊ : R8)})
   uI := fun r =>
   (k5 r).nullMeasurableSet.inter (nullMeasurableSet_lt aemeasurable_const
     (v r).1.aemeasurable.nnnorm.coe_nnreal_ennreal)
  have h8 : (⋃ r : Fin m, A r ∩ {t : R | ofReal s < (‖((v r).1 : R → Q) t‖₊ : R8)}) ⊆
   {t : R | ofReal s < (‖H t‖₊ : R8)} := by
   intro t ht; obtain ⟨r,kg,kd⟩ := uM.mp ht; refine pM.mpr (lY (pM.mp kd) ?_)
   have hY := (hI r t kg).trans (le_abs_self (H t)); rw [← norm_eq_abs] at hY; exact_mod_cast hY
  calc (∑ r : Fin m, uI (A r ∩ _))
    = uI (⋃ r ∈ (Finset.univ : Finset (Fin m)), A r ∩ _) := (measure_biUnion_finset₀
         (fun r1 _ r2 _ Z => ((T Z).mono inter_subset_left inter_subset_left).aedisjoint)
         (fun r _ => k7 r)).symm
    _ ≤ _ := by simpa using mM h8
 have hO : ofReal p * (∑ r : Fin m, ∫⁻ s in Ioi (0 : R), ofReal (ψ (uI (Ev r ∩
   {t : R | ofReal s < (‖((v r).1 : R → Q) t‖₊ : R8)})).toReal (q r))) ≤
  eN uI p 1 H := by
  rw [← lintegral_finsetSum' _ fun r _ => by
   have J : Antitone fun s : R => (uI (Ev r ∩ {t : R | ofReal s <
     (‖((v r).1 : R → Q) t‖₊ : R8)})).toReal := fun s1 s2 hs =>
    tM (mT _ _) (mM fun t ht => ⟨ht.1, pM.mpr (lX (oL hs) (pM.mp ht.2))⟩)
   exact ((((J.measurable.max mK).pow_const _).sub mK)).ennreal_ofReal.aemeasurable,
   ar uI e]
  exact F5 (q2 mG kb) _
 have y : eN uI p 1 H ≠ ⊤ := by
  have W : ∀ t, ‖H t‖ ≤ ((2 : R) ^ m)⁻¹ *
   ∑ o : Fin m → Bool, ∑ r : Fin m, ‖((v r).1 : R → Q) t‖ := fun t => by
   rw [rN (bM fun _ => nN _),bG]; exact gL (sL fun o _ =>
    (nS _ _).trans (sL fun r _ => by rw [y3,bE,u1])) (by positivity)
  have hG : ∀ t, (((2 : R) ^ m)⁻¹ * ∑ _ : Fin m → Bool, ∑ r : Fin m, ‖((v r).1 : R → Q) t‖) =
   ∑ r : Fin m, ‖((v r).1 : R → Q) t‖ := fun _ => by simp
  simp_rw [hG] at W; refine ne_of_lt (lX (al (g := fun t => ∑ r : Fin m, ‖((v r).1 : R → Q) t‖) p
    (aA _ fun u => (W u).trans (le_abs_self _))) ?_)
  have hh : ∀ F : Finset (Fin m), eN uI p 1
    (fun t => ∑ r ∈ F, ‖((v r).1 : R → Q) t‖) < ⊤ := fun F => by
   induction F using Finset.induction_on with
   | empty =>
    simp_rw [sY]; exact (am (K := R) uI p).trans_lt
     ENNReal.zero_lt_top
   | @insert j F hj ihF =>
    simp_rw [sI hj]; refine lX (az (K := R) uI h6.le (v j).1.aemeasurable.norm
     (B4 F fun r _ => (v r).1.aemeasurable.norm))
     (ENNReal.add_lt_top.mpr ⟨?_,ihF⟩)
    exact lX
     (al p (aA _ fun t => by simp)) (v j).2
  exact hh Finset.univ
 have B := tM y hO; rw [sM, Gl fun r _ => nT y (by
   have hW : (∑ j : Fin m, ofReal p * ∫⁻ s in Ioi (0 : R), ofReal (ψ (uI (Ev j ∩ {t : R | ofReal s <
     (‖((v j).1 : R → Q) t‖₊ : R8)})).toReal (q j))) ≤
    eN uI p 1 H := by rwa [← sM]
   exact (sO (f := fun j : Fin m => ofReal p * ∫⁻ s in Ioi (0 : R), ofReal (ψ (uI (Ev j ∩
     {t : R | ofReal s < (‖((v j).1 : R → Q) t‖₊ : R8)})).toReal (q j)))
    (fun _ _ => bot_le) (mU r)).trans hW)] at B
 exact B.trans ho
private lemma b9 {W K : Type*} [MS W] [RK K] {u : Measure W} {p : R} [Fact (1 ≤ p)]
 (S : be K p →L[K] Lp (bf K p) 1 u)
 {m : ℕ} {e : R} (hε : 0 ≤ e)
 {idx : Fin m → ℕ} (h6 : Function.Injective idx)
 (g : Fin m → Lp (bf K p) 1 u)
 (h7 : ∀ r, ‖S (bl K p (idx r)) - g r‖ ≤ e) :
 bG (fun s : Fin m → Bool => ‖∑ r : Fin m, bD K (s r) • g r‖) ≤
  ‖S‖ * p * (m : R) ^ (1 / p) + (m : R) * e := by
 classical
 have b : ∀ s : Fin m → Bool,
  ‖∑ r : Fin m, bD K (s r) • g r‖ ≤ ‖S‖ * p * (m : R) ^ (1 / p) + (m : R) * e := by
  intro s; have a : (∑ r : Fin m, bD K (s r) • g r) = S (∑ r : Fin m, bD K (s r) • bl K p (idx r)) -
    ∑ r : Fin m, bD K (s r) • (S (bl K p (idx r)) - g r) := by
   rw [E1,← I0]
   exact sC rfl fun r _ => by rw [map_smul,← smul_sub,sub_sub_cancel]
  have h1 : ‖∑ r : Fin m, bD K (s r) • g r‖ ≤ ‖S (∑ r : Fin m, bD K (s r) • bl K p (idx r))‖ +
    ∑ r : Fin m, ‖S (bl K p (idx r)) - g r‖ := by
   rw [a]; exact (norm_sub_le _ _).trans (u8 ((nS _ _).trans
    (sL fun r _ => by rw [y3 (bD K (s r)),bE,u1])) _)
  have hx : ‖∑ r : Fin m, bD K (s r) • bl K p (idx r)‖ = p * (m : R) ^ (1 / p) := by
   let A : Finset ℕ := Finset.univ.image idx; let coeff : ℕ → K := fun k =>
    if h : ∃ r : Fin m, idx r = k then bD K (s h.choose) else 1
   have d : (∑ r : Fin m, bD K (s r) • bl K p (idx r)) = ∑ k ∈ A, coeff k • bl K p k := by
    rw [B6 fun r1 _ r2 _ h => h6 h]; refine sC rfl fun r _ => ?_
    have c : ∃ j : Fin m, idx j = idx r := ⟨r,rfl⟩; simp only [coeff,x7 c,h6 c.choose_spec]
   rw [d, bq K p A coeff fun k _ => by
    dsimp [coeff]; split_ifs <;> simp [bE],
    cJ _ h6, cU, j6]
  have hS : ‖S (∑ r : Fin m, bD K (s r) • bl K p (idx r))‖ ≤ ‖S‖ * p * (m : R) ^ (1 / p) := by
   have := S.le_opNorm (∑ r : Fin m, bD K (s r) • bl K p (idx r)); rwa [hx,← u4] at this
  have hE : (∑ r : Fin m, ‖S (bl K p (idx r)) - g r‖) ≤ (m : R) * e := (sL fun r _ => h7 r).trans_eq
    (by rw [sK,cU,j6,nM])
  have _ := hε; linarith
 exact (bL b).trans_eq (bI m (‖S‖ * p * (m : R) ^ (1 / p) + (m : R) * e))
private lemma ca {W : Type*} [MS W] {Q : Type*} [RK Q] (u : Measure W) {p : R} (h6 : 1 < p)
 [Fact (1 ≤ p)]
 (S : be Q p →L[Q] Lp (bf Q p) 1 u) :
 ∀ γ > 0, ∃ δ > 0, ∀ k : ℕ, ∫ w, (bY p δ
   (((S (bl Q p k) : W → bf Q p) w).1 : R → Q)).toReal ∂u < γ := by
 classical
 have H : 0 < p := z1.trans h6; have F : 0 < 1 / p := oD.mpr H
 have zl : 1 / p ≤ 1 := (v5 H).mpr h6.le
 let tf : R → bf Q p → R := fun δ g => (bY p δ (g.1 : R → Q)).toReal
 have B : ∀ {δ : R}, 0 < δ → ∀ f : Lp (bf Q p) 1 u, Ig (fun w => tf δ (f w)) u := by
  intro δ hδ f; have z5 : Continuous (tf δ) := Metric.continuous_iff.mpr fun g1 e hε =>
   ⟨e, hε, fun g2 h => by rw [j0]; exact (b5 h6 hδ g2 g1).trans_lt (by rwa [y5] at h)⟩
  refine ((mY.mp (lP f)).norm).mono'
   (z5.comp_aestronglyMeasurable (lA f))
   (aA _ fun w => ?_)
  rw [rN tN,LS.nd]; exact tM (f w).2.ne (bZ p δ _)
 have ho : ∀ k : ℕ, ∀ c > 0, ∃ δ0 > 0, ∀ δ, 0 < δ → δ ≤ δ0 → ∫ w, tf δ (S (bl Q p k) w) ∂u < c := by
  intro k c hc; set f := S (bl Q p k)
  have zf : Tendsto (fun n : ℕ => ∫ w, tf (((n : R) + 1)⁻¹) (f w) ∂u) atTop (𝓝 0) := by
   simpa using tendsto_integral_of_dominated_convergence (fun w => ‖(f : W → _) w‖)
    (fun n => (B (by positivity) f).aestronglyMeasurable)
    ((mY.mp (lP f)).norm)
    (fun n => aA _ fun w => by rw [rN tN,LS.nd]; exact tM (f w).2.ne (bZ p _ _))
    (aA _ fun w => b3 (f w))
  obtain ⟨N,hN⟩ := (tP.mp zf) c hc; refine ⟨((N : R) + 1)⁻¹,by positivity,fun δ hδ hI => ?_⟩
  have kZ : ∫ w, tf δ (f w) ∂u ≤ ∫ w, tf (((N : R) + 1)⁻¹) (f w) ∂u :=
   y7 (B hδ f) (B (by positivity) f) fun w => tM ((bZ p _ _).trans_lt (f w).2).ne
     (q1 (A0 hI))
  refine kZ.trans_lt ?_
  have h := hN N v9; rwa [j0,v1,aN (y6 fun _ => tN)] at h
 intro γ hγ; by_contra kS; push Not at kS
 have k5 : Tendsto (fun m : ℕ => ((‖S‖ + 1) * p) * (m : R) ^ (1 / p - 1)) atTop (𝓝 0) := by
  have zn : 1 / p - 1 < 0 := sub_neg.mpr ((div_lt_one H).mpr h6)
  simpa using ((tendsto_rpow_neg_atTop (neg_pos.mpr zn)).comp tendsto_natCast_atTop_atTop).const_mul
   ((‖S‖ + 1) * p)
 obtain ⟨m0,kX⟩ := (tP.mp k5) (γ / 8) (by positivity)
 set m : ℕ := max m0 1; have ke : 0 < m := lY z1 (x1 m0 1); have kP : (0 : R) < m := cP.mpr ke
 have kc : (‖S‖ + 1) * p * (m : R) ^ (1 / p) < γ / 8 * (m : R) := by
  have h1 := kX m (x2 m0 1); rw [j0,v1,aN (by positivity)] at h1
  have h2 := E3 h1 kP; rwa [u4,← Real.rpow_add_one kP.ne',sub_add_cancel] at h2
 let ψ : R → R → R := fun d q => (max d q) ^ (1 / p) - q ^ (1 / p)
 have kH : ∀ d q, 0 ≤ q → 0 ≤ ψ d q := fun d q hη => I3.mpr (rL hη (x1 d q) F.le)
 have C : ∀ d {η1 η2}, 0 ≤ η1 → η1 ≤ η2 → ψ d η2 ≤ ψ d η1 := by
  intro d η1 η2 kT zj; dsimp [ψ]; by_cases z4 : d ≤ η2
  · rw [max_eq_right z4,sub_self]; exact kH d η1 kT
  · rw [max_eq_left (le_of_not_ge z4),max_eq_left (zj.trans (le_of_not_ge z4))]
    exact sub_le_sub_left (rL kT zj F.le) _
 have kR : ∀ {d d' q b}, 0 ≤ d' → 0 ≤ b → b ≤ q → d - q ≤ d' →
  ψ d q ≤ (d' + b) ^ (1 / p) - b ^ (1 / p) := by
  intro d d' q b zO hb kO zQ; refine le_trans ?_ (b6 F zl zO hb kO)
  dsimp [ψ]; refine sub_le_sub_right
   (rL ((hb.trans kO).trans (x1 d q)) ?_ F.le) _
  exact max_le (by linarith) (by linarith)
 let psiInt : (R → Q) → Set R → R → R := fun g E q => (ofReal p * ∫⁻ s in Ioi (0 : R), ofReal
   (ψ (uI (E ∩ {t : R | ofReal s < (‖g t‖₊ : R8)})).toReal q)).toReal
 have ka : ∀ (g : bf Q p) (E : Set R), Tendsto
  (fun n : ℕ => psiInt (g.1 : R → Q) E (((n : R) + 1)⁻¹)) atTop
   (𝓝 (eN uI p 1 (E.indicator (g.1 : R → Q))).toReal) := by
  intro g E; have zt : ∀ s : R, 0 < s → {t : R | ofReal s < (‖E.indicator (g.1 : R → Q) t‖₊ : R8)} =
    E ∩ {t : R | ofReal s < (‖(g.1 : R → Q) t‖₊ : R8)} := by
   intro s hs; ext t; simp only [pM,mem_inter_iff]; by_cases ht : t ∈ E
   · simp [ht]
   · simp [ht]
  have zo : (∫⁻ s in Ioi (0 : R), ⨆ n : ℕ, ofReal (ψ (uI (E ∩ {t : R | ofReal s <
    (‖(g.1 : R → Q) t‖₊ : R8)})).toReal (((n : R) + 1)⁻¹))) =
   ⨆ n : ℕ, ∫⁻ s in Ioi (0 : R), ofReal (ψ (uI (E ∩ {t : R | ofReal s <
     (‖(g.1 : R → Q) t‖₊ : R8)})).toReal (((n : R) + 1)⁻¹)) := by
   refine lintegral_iSup (fun n => ?_) (fun i j k3 s => oL (C _ (by positivity)
     (inv_anti₀ (by positivity) (by exact_mod_cast C7 k3 1))))
   have ko : Antitone fun s : R => (uI (E ∩ {t : R | ofReal s <
     (‖(g.1 : R → Q) t‖₊ : R8)})).toReal := fun s1 s2 hs =>
    tM (mT _ _) (mM fun t ht => ⟨ht.1, pM.mpr (lX (oL hs) (pM.mp ht.2))⟩)
   exact ((((ko.measurable.max mK).pow_const _).sub mK)).ennreal_ofReal
  have zA : ∀ s ∈ Ioi (0 : R), (⨆ n : ℕ, ofReal (ψ (uI (E ∩ {t : R | ofReal s <
    (‖(g.1 : R → Q) t‖₊ : R8)})).toReal (((n : R) + 1)⁻¹))) =
   uI {t : R | ofReal s < (‖E.indicator (g.1 : R → Q) t‖₊ : R8)} ^ (1 / p) := by
   intro s hs; set d := (uI (E ∩ {t : R | ofReal s < (‖(g.1 : R → Q) t‖₊ : R8)})).toReal
   have zG : Tendsto (fun n : ℕ => ofReal (ψ d (((n : R) + 1)⁻¹))) atTop
    (𝓝 (ofReal (d ^ (1 / p)))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have kQ : Tendsto (fun n : ℕ => ((n : R) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
     (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ => (max d (((n : R) + 1)⁻¹)) ^ (1 / p)) atTop
     (𝓝 ((max d 0) ^ (1 / p))) :=
     ((tendsto_const_nhds.max kQ).rpow_const (Or.inr F.le))
    have h2 : Tendsto (fun n : ℕ => (((n : R) + 1)⁻¹) ^ (1 / p)) atTop (𝓝 (0 ^ (1 / p))) :=
     kQ.rpow_const (Or.inr F.le)
    have zb : 0 ≤ d := ENNReal.toReal_nonneg; have h3 := h1.sub h2
    rw [max_eq_left zb,Real.zero_rpow F.ne',v1] at h3; exact h3
   have zi := B1 (tendsto_atTop_iSup fun i j k3 => oL (C d (by positivity)
     (inv_anti₀ (by positivity) (by exact_mod_cast C7 k3 1)))) zG
   rw [zi,zt s hs,← oW tN F.le,oT (mT _ _)]
  have kn : ofReal p * (⨆ n : ℕ, ∫⁻ s in Ioi (0 : R), ofReal (ψ (uI (E ∩ {t : R | ofReal s <
    (‖(g.1 : R → Q) t‖₊ : R8)})).toReal (((n : R) + 1)⁻¹))) =
   eN uI p 1 (E.indicator (g.1 : R → Q)) := by
   rw [← zo,lG mG zA,ar uI H]
  have zk : eN uI p 1 (E.indicator (g.1 : R → Q)) ≠ ⊤ := nT g.2.ne
    (al p (aA _ fun x => C1 (s := E) _ x))
  rw [ENNReal.mul_iSup] at kn
  have kD : Tendsto (fun n : ℕ => ofReal p * ∫⁻ s in Ioi (0 : R), ofReal
   (ψ (uI (E ∩ {t : R | ofReal s < (‖(g.1 : R → Q) t‖₊ : R8)})).toReal (((n : R) + 1)⁻¹))) atTop
   (𝓝 (eN uI p 1 (E.indicator (g.1 : R → Q)))) :=
   kn ▸ tendsto_atTop_iSup fun i j k3 => F5 (lM fun s => oL (C _ (by positivity)
     (inv_anti₀ (by positivity) (by exact_mod_cast C7 k3 1)))) _
  exact (ENNReal.continuousAt_toReal zk).tendsto.comp kD
 have kq : ∀ (f : Lp (bf Q p) 1 u) {e : R} (hε : 0 < e), ∃ (sf : SF W (bf Q p)) (z : Ig sf u),
   ‖f - (mY.mpr z).toLp sf‖ < e := by
  intro f e hε; obtain ⟨g,zP,zT⟩ := Metric.mem_closure_iff.mp
   (Lp.simpleFunc.dense (E := bf Q p) (p := 1) (μ := u) q9 f) e hε
  let gs : Lp.simpleFunc (bf Q p) 1 u := ⟨g,zP⟩
  let sf : SF W (bf Q p) := Lp.simpleFunc.toSimpleFunc gs
  have kd : (sf : W → bf Q p) =ᵐ[u] (g : W → bf Q p) := D9 gs
  have z : Ig sf u := mY.mp ((lP g).ae_eq kd.symm)
  have zv : g = (mY.mpr z).toLp sf := by rw [lE]; exact kd.symm.trans (mY.mpr z).coeFn_toLp.symm
  exact ⟨sf,z,by rwa [← zv,← y5]⟩
 have z7 : ∀ (prev : Finset ℕ) (aBound : R) (ha : 0 < aBound),
  ∃ (k : ℕ) (sf : SF W (bf Q p)) (z : Ig sf u) (E : bf Q p → Set R) (a τ : R), k ∉ prev ∧ 0 < a ∧ a
   ≤ aBound ∧ 0 < τ ∧
   ‖S (bl Q p k) - (mY.mpr z).toLp sf‖ < γ / (16 * (m : R)) ∧
   (∀ v, MT (E v) ∧ uI (E v) ≤ ofReal a) ∧
   (E 0 = ∅) ∧
   (∀ q, 0 ≤ q → q ≤ τ →
    γ / 4 ≤ ∑ v ∈ sf.range, (u (sf ⁻¹' {v})).toReal * psiInt (v.1 : R → Q) (E v) q) := by
  intro prev aBound ha; have kW : ∀ k : ℕ, ∃ d > 0, ∀ δ, 0 < δ → δ ≤ d →
   ∫ w, tf δ (S (bl Q p k) w) ∂u < γ := fun k => ho k γ hγ
  choose dPrev hY h7 using kW
  have k0 : ∃ d1 > 0, d1 < 1 ∧ d1 ^ (1 / (2 * p)) * (‖S‖ * p + γ + 1) < γ / 4 := by
   have ht : Tendsto (fun n : ℕ =>
    (((n : R) + 2)⁻¹) ^ (1 / (2 * p)) * (‖S‖ * p + γ + 1)) atTop (𝓝 0) := by
    have h0 : (0 : R) ^ (1 / (2 * p)) * (‖S‖ * p + γ + 1) = 0 := by
     rw [Real.zero_rpow (by positivity),zero_mul]
    rw [← h0]; exact (((tendsto_inv_atTop_zero.comp
     (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : R))))).rpow_const
     (Or.inr (by positivity))).mul_const (‖S‖ * p + γ + 1))
   obtain ⟨N,hN⟩ := (tP.mp ht) (γ / 4) (by positivity)
   refine ⟨((N : R) + 2)⁻¹,by positivity,inv_lt_one_of_one_lt₀ (by linarith),?_⟩
   have zh := hN N v9; rw [j0,v1,aN (by positivity)] at zh
   exact zh
  obtain ⟨d1,ky,kM,kL⟩ := k0; set dMax : R := min (min d1 (aBound ^ 2))
   (if h9 : prev.Nonempty then prev.inf' h9 dPrev else 1)
  have G : 0 < dMax := by
   refine lt_min (lt_min ky (sq_pos_of_pos ha)) ?_
   split_ifs with h9
   · exact (Finset.lt_inf'_iff h9).mpr fun k _ => hY k
   · exact z1
  obtain ⟨k,z8⟩ := kS (dMax / 2) (v6 G); set δ : R := dMax / 2
  have A : 0 < δ := v6 G; have O : δ ≤ dMax := (half_lt_self G).le
  have km : δ < 1 := (O.trans ((x4 _ _).trans (x4 _ _))).trans_lt kM
  have kG : k ∉ prev := fun kN => by
   have hI : δ ≤ dPrev k := O.trans ((x3 _ _).trans (by
    rw [x7 ⟨k,kN⟩]; exact Finset.inf'_le dPrev kN))
   exact E4.mpr z8 (h7 k δ A hI)
  set a : R := sqrt δ; have hD : 0 < a := sqrt_pos.mpr A; have k8 : a ≤ aBound := by
   rw [← sqrt_sq ha.le]; exact A1 (O.trans ((x4 _ _).trans (x3 _ _)))
  obtain ⟨sf,z,T⟩ := kq (S (bl Q p k))
   (show 0 < min (γ / (16 * (m : R))) (γ / 8) by positivity)
  have zd : 7 * γ / 8 ≤ ∫ w, tf δ (sf w) ∂u := by
   have zE : ∫ w, tf δ (S (bl Q p k) w) ∂u - ∫ w, tf δ (sf w) ∂u ≤
    ‖S (bl Q p k) - (mY.mpr z).toLp sf‖ := by
    have hW : Ig (fun w => tf δ (sf w)) u := (B A ((mY.mpr z).toLp sf)).congr
      ((mY.mpr z).coeFn_toLp.mono fun w hω => by dsimp; rw [hω])
    rw [← integral_sub (B A _) hW]; refine (integral_mono_ae ((B A _).sub hW)
     ((mY.mp (lP (S (bl Q p k) - (mY.mpr z).toLp sf))).norm)
     ?_).trans_eq (by
      rw [lD,F3,y9 (lA _)])
    filter_upwards [Lp.coeFn_sub (S (bl Q p k)) ((mY.mpr z).toLp sf),
     (mY.mpr z).coeFn_toLp] with w h1 h2
    rw [Pi.sub_apply,h2] at h1; exact (le_abs_self _).trans ((b5 h6 A _ _).trans_eq
     (x8 norm h1).symm)
   linarith [T.trans_le (x3 _ _)]
  choose Eraw kr kh kj using fun v : bf Q p => b7 h6 v A km
  let E : bf Q p → Set R := fun v => if v = 0 then ∅ else Eraw v
  have ks : ∀ v, MT (E v) ∧ uI (E v) ≤ ENNReal.ofReal a := by
   intro v; dsimp [E]; split_ifs with hv
   · exact ⟨MeasurableSet.empty,by simp⟩
   · exact ⟨kr v,kh v⟩
  have zm : (∫ w, tf δ (sf w) ∂u) = ∑ v ∈ sf.range, (u (sf ⁻¹' {v})).toReal * tf δ v := by
   have kn : (fun w => tf δ (sf w)) = sf.map (tf δ) := rfl; have kU : tf δ 0 = 0 := by
    dsimp [tf]; have h0 : bY p δ ((0 : bf Q p).1 : R → Q) = 0 :=
     nonpos_iff_eq_zero.mp ((bZ p δ _).trans (by
       have k7 : ((0 : bf Q p).1 : R → Q) =ᵐ[uI] 0 := D4; rw [ak p 1 k7,am]))
    simp [h0]
   have kw : ∀ v ∈ sf.range, v ≠ 0 → u (sf ⁻¹' {v}) < ⊤ := fun v _ hv => by
    have X := (z.indicator (sf.measurableSet_fiber v)).2; rw [fB] at X
    have kp : u (sf ⁻¹' {v}) * ‖v‖ₑ < ⊤ := lt_of_eq_of_lt (by
     rw [u5,← lK,← lI (sf.measurableSet_fiber v)]; exact lC fun w => by
      by_cases hω : w ∈ sf ⁻¹' {v} <;>
       simp [hω,show w ∈ sf ⁻¹' {v} → sf w = v from id]) X
    by_contra ku
    rw [E4,top_le_iff] at ku; rw [ku,ENNReal.top_mul (enorm_ne_zero.mpr hv)] at kp
    exact lt_irrefl ⊤ kp
   have Y : (fun w => tf δ (sf w)) =
    fun w => ∑ v ∈ sf.range, (sf ⁻¹' {v}).indicator (fun _ => tf δ v) w := by
    funext w
    rw [sE (f := fun v => (sf ⁻¹' {v}).indicator (fun _ => tf δ v) w) (sf w)
     (fun v _ h9 => F7 (fun h => h9 (F6.mp (mem_preimage.mp h)).symm) _)
     (fun h => absurd (sf.mem_range_self w) h),
     iM (s := sf ⁻¹' {sf w}) (mem_preimage.mpr (mem_singleton _)) _]
   rw [Y, iJ _ fun v hv => by
    by_cases Z : v = 0
    · subst Z; simp [kU]
    · exact (y0 (kw v hv Z).ne).integrable_indicator
       (sf.measurableSet_fiber v)]
   refine sC rfl fun v hv => ?_
   by_cases Z : v = 0
   · subst Z; simp [kU]
   · rw [y8 _ (sf.measurableSet_fiber v),qM]
     rfl
  have z9 : (∑ v ∈ sf.range, (u (sf ⁻¹' {v})).toReal * ‖v‖) ≤ ‖S‖ * p + γ := by
   have kn : (∑ v ∈ sf.range, (u (sf ⁻¹' {v})).toReal * ‖v‖) = ‖(mY.mpr z).toLp sf‖ := by
    rw [a2 sf z]; exact sC rfl fun v _ => u5 _ _
   rw [kn]; have zR : ‖(mY.mpr z).toLp sf‖ ≤
    ‖S (bl Q p k)‖ + ‖S (bl Q p k) - (mY.mpr z).toLp sf‖ := by
    simpa [norm_sub_rev] using norm_le_insert (S (bl Q p k))
     ((mY.mpr z).toLp sf)
   have zS : ‖S (bl Q p k)‖ ≤ ‖S‖ * p := by simpa [bn Q p k] using S.le_opNorm (bl Q p k)
   linarith [T.trans_le (x3 _ _)]
  have zw : γ / 2 ≤ ∑ v ∈ sf.range, (u (sf ⁻¹' {v})).toReal *
   (eN uI p 1 ((E v).indicator (v.1 : R → Q))).toReal := by
   have h1 : (∑ v ∈ sf.range, (u (sf ⁻¹' {v})).toReal * tf δ v) ≤
    (∑ v ∈ sf.range, (u (sf ⁻¹' {v})).toReal * (eN uI p 1 ((E v).indicator (v.1 : R → Q))).toReal) +
    δ ^ (1 / (2 * p)) * (∑ v ∈ sf.range, (u (sf ⁻¹' {v})).toReal * ‖v‖) := by
    rw [sM,← sA]; refine sL fun v _ => ?_; by_cases hv : v = 0
    · subst hv
      have zH : bY p δ ((0 : bf Q p).1 : R → Q) = 0 := nonpos_iff_eq_zero.mp ((bZ p δ _).trans (by
        have k7 : ((0 : bf Q p).1 : R → Q) =ᵐ[uI] 0 := D4; rw [ak p 1 k7,am]))
      have zr : tf δ 0 = 0 := by simp [tf,zH]
      have zL : (eN uI p 1 ((E 0).indicator ((0 : bf Q p).1 : R → Q))).toReal = 0 := by
       simp only [E,↓reduceIte,indicator_empty]; change (eN uI p 1 (0 : R → Q)).toReal = 0
       rw [am,Gb]
      simp only [zr,zL,y2,u3,u0]; exact v9
    · calc (u (sf ⁻¹' {v})).toReal * tf δ v ≤ (u (sf ⁻¹' {v})).toReal *
            ((eN uI p 1 ((Eraw v).indicator (v.1 : R → Q))).toReal + δ ^ (1 / (2 * p)) * ‖v‖) :=
            gL (kj v) tN
        _ = (u (sf ⁻¹' {v})).toReal * (eN uI p 1 ((E v).indicator (v.1 : R → Q))).toReal +
            δ ^ (1 / (2 * p)) * ((u (sf ⁻¹' {v})).toReal * ‖v‖) := by
            simp only [E,x6 hv]; ring
   have h2 : δ ^ (1 / (2 * p)) * (∑ v ∈ sf.range, (u (sf ⁻¹' {v})).toReal * ‖v‖) < γ / 4 := by
    refine lX ?_ kL
    have kV : δ ≤ d1 := O.trans ((x4 _ _).trans (x4 _ _))
    exact mul_le_mul (rL A.le kV (by positivity))
     (by linarith) (sG fun _ _ => by positivity) (by positivity)
   linarith
  have k4 : Tendsto (fun n : ℕ => ∑ v ∈ sf.range, (u (sf ⁻¹' {v})).toReal * psiInt (v.1 : R → Q)
   (E v) (((n : R) + 1)⁻¹)) atTop
   (𝓝 (∑ v ∈ sf.range, (u (sf ⁻¹' {v})).toReal *
    (eN uI p 1 ((E v).indicator (v.1 : R → Q))).toReal)) :=
   B2 _ fun v _ => (ka v (E v)).const_mul _
  obtain ⟨Nτ,ze⟩ := (tP.mp k4) (γ / 4) (by positivity)
  refine ⟨k, sf, z, E, a, ((Nτ : R) + 1)⁻¹, kG, hD, k8, by positivity,
   lY T (x4 _ _), ks, by simp [E], fun q hη zc => ?_⟩
  have zK := ze Nτ v9; rw [j0,abs_lt] at zK
  have za : γ / 4 ≤ ∑ v ∈ sf.range, (u (sf ⁻¹' {v})).toReal *
   psiInt (v.1 : R → Q) (E v) (((Nτ : R) + 1)⁻¹) := by linarith
  refine za.trans (sL fun v _ => gL ?_ tN)
  refine tM ?_ (F5 (lM fun s => oL (C _ hη zc)) _)
  refine nT v.2.ne ?_
  rw [ar uI H]; refine F5 (q2 mG fun s _ => ?_) _
  calc ofReal (ψ (uI (E v ∩ {t : R | ofReal s < (‖(v.1 : R → Q) t‖₊ : R8)})).toReal q)
    ≤ ofReal ((uI (E v ∩ {t : R | ofReal s < (‖(v.1 : R → Q) t‖₊ : R8)})).toReal ^ (1 / p)) := by
        refine oL ?_
        dsimp [ψ]; set d0 := (uI (E v ∩ {t : R | ofReal s < (‖(v.1 : R → Q) t‖₊ : R8)})).toReal
        by_cases hd : d0 ≤ q
        · rw [max_eq_right hd,sub_self]; positivity
        · rw [max_eq_left (le_of_not_ge hd)]; linarith [rP hη (1 / p)]
    _ ≤ _ := by
        rw [← oW tN F.le,oT (mT _ _)]; exact eR (mM inter_subset_right) F.le
 have kC : ∃ (idx : Fin m → ℕ) (sf : Fin m → SF W (bf Q p)) (z : ∀ r, Ig (sf r) u)
  (E : Fin m → bf Q p → Set R)
  (a τ : Fin m → R),
  Function.Injective idx ∧
  (∀ r, 0 < a r ∧ 0 < τ r ∧ ‖S (bl Q p (idx r)) - (mY.mpr (z r)).toLp (sf r)‖ < γ / (16 * (m : R)) ∧
   (∀ v, MT (E r v) ∧ uI (E r v) ≤ ofReal (a r)) ∧
   E r 0 = ∅ ∧
   ∀ q, 0 ≤ q → q ≤ τ r → γ / 4 ≤ ∑ v ∈ (sf r).range, (u ((sf r) ⁻¹' {v})).toReal * psiInt
    (v.1 : R → Q) (E r v) q) ∧
  (∀ r l : Fin m, r < l → a l ≤ τ r / (2 : R) ^ (l.1 - r.1)) := by
  let Tuple := Σ' (k : ℕ) (sf : SF W (bf Q p)), PSigma fun _ : Ig sf u => (bf Q p → Set R) × R × R
  let build : ∀ r : ℕ, {L : List Tuple // L.length = r ∧ (∀ i (hi : i < L.length),
    let ti := L.get ⟨i,hi⟩; 0 < ti.2.2.2.2.1 ∧ 0 < ti.2.2.2.2.2 ∧
    ‖S (bl Q p ti.1) - (mY.mpr ti.2.2.1).toLp ti.2.1‖ < γ / (16 * (m : R)) ∧
    (∀ v, MT (ti.2.2.2.1 v) ∧ uI (ti.2.2.2.1 v) ≤ ofReal ti.2.2.2.2.1) ∧
    ti.2.2.2.1 0 = ∅ ∧
    (∀ q, 0 ≤ q → q ≤ ti.2.2.2.2.2 → γ / 4 ≤ ∑ v ∈ ti.2.1.range, (u (ti.2.1 ⁻¹' {v})).toReal *
      psiInt (v.1 : R → Q) (ti.2.2.2.1 v) q)) ∧
   (L.map (fun t => t.1)).Nodup ∧
   (∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
    (L.get ⟨j,hj⟩).2.2.2.2.1 ≤ (L.get ⟨i,hi⟩).2.2.2.2.2 / (2 : R) ^ (j - i))} := by
   intro r; induction r with
   | zero => exact ⟨[], rfl, fun _ h => absurd h (Nat.not_lt_zero _), List.nodup_nil,
    fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
   | succ r ih =>
    rcases ih with ⟨L,k2,hh,h8,hG⟩
    let prev : Finset ℕ := (L.map fun t => t.1).toFinset
    let bounds : Finset R := insert 1 ((Finset.univ : Finset (Fin L.length)).image
     fun i => (L.get i).2.2.2.2.2 / (2 : R) ^ (r - i.1))
    have kI : 0 < bounds.min' (Finset.insert_nonempty 1 _) := by
     rw [Finset.lt_min'_iff]; intro b hb; rcases Finset.mem_insert.mp hb with rfl | zF
     · exact z1
     · obtain ⟨i,_,rfl⟩ := mB.mp zF
       exact v4 (hh i.1 i.2).2.1 (by positivity)
    have kb := z7 prev (bounds.min' (Finset.insert_nonempty 1 _)) kI; let k := kb.choose
    let sf := kb.choose_spec.choose; have z := kb.choose_spec.choose_spec.choose
    let E := kb.choose_spec.choose_spec.choose_spec.choose
    let a := kb.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let τ := kb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    rcases kb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec with
     ⟨z3,hD,k8,kl,kt,zJ,zC,kv⟩
    let tNew : Tuple := ⟨k, sf, ⟨z,E,a,τ⟩⟩; refine ⟨L ++ [tNew],by simp [k2],?_,?_,?_⟩
    · intro i hi
      by_cases V : i < L.length
      · have zM : (L ++ [tNew]).get ⟨i,hi⟩ = L.get ⟨i,V⟩ := by
         simp [List.get_eq_getElem,List.getElem_append_left V]
        dsimp only; rw [zM]; exact hh i V
      · have zp : i = L.length := by simp at hi; omega
        subst zp; have zI : (L ++ [tNew]).get ⟨L.length,hi⟩ = tNew := by simp [List.get_eq_getElem]
        dsimp only; rw [zI]
        exact ⟨hD,kl,kt,zJ,zC,kv⟩
    · rw [List.map_append,List.nodup_append]
      refine ⟨h8,List.nodup_singleton _,fun x hx y hy zy => ?_⟩
      rw [List.map_singleton,List.mem_singleton] at hy; subst hy; subst zy
      exact z3 (List.mem_toFinset.mpr hx)
    · intro i j hi hj k3
      by_cases kF : j < L.length
      · have V : i < L.length := k3.trans kF
        have z6 : (L ++ [tNew]).get ⟨i,hi⟩ = L.get ⟨i,V⟩ := by
         simp [List.get_eq_getElem,List.getElem_append_left V]
        have kY : (L ++ [tNew]).get ⟨j,hj⟩ = L.get ⟨j,kF⟩ := by
         simp [List.get_eq_getElem,List.getElem_append_left kF]
        rw [z6,kY]; exact hG i j V kF k3
      · have zs : j = L.length := by simp at hj; omega
        have V : i < L.length := by omega
        subst zs; have z6 : (L ++ [tNew]).get ⟨i,hi⟩ = L.get ⟨i,V⟩ := by
         simp [List.get_eq_getElem,List.getElem_append_left V]
        have kY : (L ++ [tNew]).get ⟨L.length,hj⟩ = tNew := by simp [List.get_eq_getElem]
        rw [z6,kY]; exact k8.trans (Finset.min'_le bounds _ (mN
         (mB.mpr ⟨⟨i,V⟩, mU _, by simp [k2]⟩)))
  obtain ⟨L,k2,hh,h8,hG⟩ := build m; let idx : Fin m → ℕ := fun r => (L.get ⟨r.1,by omega⟩).1
  let sf : ∀ _ : Fin m, SF W (bf Q p) := fun r => (L.get ⟨r.1,by omega⟩).2.1
  let z : ∀ r : Fin m, Ig (sf r) u := fun r => (L.get ⟨r.1,by omega⟩).2.2.1
  let E : Fin m → bf Q p → Set R := fun r => (L.get ⟨r.1,by omega⟩).2.2.2.1
  let a : Fin m → R := fun r => (L.get ⟨r.1,by omega⟩).2.2.2.2.1
  let τ : Fin m → R := fun r => (L.get ⟨r.1,by omega⟩).2.2.2.2.2
  have M : Function.Injective idx := fun r1 r2 h => by
   have zN := List.nodup_iff_injective_get.mp h8
   have h1 : (L.map fun t => t.1).get ⟨r1.1,by simp [k2]⟩ =
    (L.map fun t => t.1).get ⟨r2.1,by simp [k2]⟩ := by simpa [idx] using h
   exact Fin.ext (Fin.mk.inj (zN h1))
  exact ⟨idx, sf, z, E, a, τ, M, fun r => hh r.1 (by omega),
   fun r l kB => hG r.1 l.1 (by omega) (by omega) kB⟩
 obtain ⟨idx,sf,z,E,a,τ,M,D,k1⟩ := kC
 let q : Fin m → R := fun r => ∑ l : Fin m, if r < l then a l else 0
 have kf : ∀ r, 0 ≤ q r := fun r => sG fun l _ => by by_cases h : r < l <;> simp [h,(D l).1.le]
 have kA : ∀ r, q r ≤ τ r := fun r => by
  calc q r ≤ ∑ l : Fin m, if r < l then τ r / (2 : R) ^ (l.1 - r.1) else 0 := sL fun l _ => by
         split_ifs with kB
         · exact k1 r l kB
         · exact v9
    _ ≤ τ r * ∑ k ∈ Finset.range m, ((2 : R)⁻¹) ^ (k + 1) := by
        rw [sM,← I1]; have zq : (Finset.univ.filter fun l : Fin m => r < l).image
         (fun l : Fin m => l.1 - r.1 - 1) ⊆ Finset.range m := fun k hk => by
         obtain ⟨l,_,rfl⟩ := mB.mp hk; exact mF.mpr (by omega)
        have zg : InjOn (fun l : Fin m => l.1 - r.1 - 1)
         (Finset.univ.filter fun l : Fin m => r < l) := fun l₁ h₁ l₂ h₂ h => by
         have zB : r.1 < l₁.1 := (mH.mp h₁).2; have zz : r.1 < l₂.1 := (mH.mp h₂).2; dsimp only at h
         exact Fin.ext (by omega)
        calc (∑ l ∈ Finset.univ.filter (fun l : Fin m => r < l), τ r / (2 : R) ^ (l.1 - r.1))
          = ∑ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
              τ r * ((2 : R)⁻¹) ^ ((l.1 - r.1 - 1) + 1) :=
              sC rfl fun l hl => by
               have kB : r.1 < l.1 := (mH.mp hl).2; rw [div_eq_mul_inv,inv_pow]; congr 3; omega
          _ = ∑ k ∈ (Finset.univ.filter fun l : Fin m => r < l).image
              (fun l : Fin m => l.1 - r.1 - 1),
              (fun k : ℕ => τ r * ((2 : R)⁻¹) ^ (k + 1)) k :=
              (B6 (f := fun k : ℕ => τ r * ((2 : R)⁻¹) ^ (k + 1)) zg).symm
          _ ≤ _ := B7 zq fun _ _ _ => gN (D r).2.1.le (by positivity)
    _ ≤ τ r * 1 := by
        refine gL ?_ (D r).2.1.le
        have k9 : ∀ K : ℕ, (∑ k ∈ Finset.range K, ((2 : R)⁻¹) ^ (k + 1)) =
         1 - ((2 : R)⁻¹) ^ K := fun K => by
         induction K with
         | zero => simp
         | succ k ih => rw [sR,ih,pow_succ]; ring
        rw [k9]; linarith [pow_nonneg (by norm_num : (0 : R) ≤ 2⁻¹) m]
    _ = τ r := u2 _
 have hO : ∀ w : W, (∑ r : Fin m, psiInt ((sf r w).1 : R → Q) (E r (sf r w)) (q r)) ≤
   bG (fun o : Fin m → Bool => ‖∑ r : Fin m, bD Q (o r) • sf r w‖) := fun w =>
  b8 h6 (fun r => sf r w) (fun r => E r (sf r w)) a (fun r => ((D r).2.2.2.1 _).1)
   (fun r => ((D r).2.2.2.1 _).2)
   (fun r => (D r).1)
 have kx : ∀ r : Fin m, psiInt ((0 : bf Q p).1 : R → Q) (E r 0) (q r) = 0 := by
  intro r; have h0 : E r 0 = ∅ := (D r).2.2.2.2.1; simp [psiInt,h0,ψ,kf r]
 have J : ∀ r : Fin m, Ig (fun w => psiInt ((sf r w).1 : R → Q) (E r (sf r w)) (q r)) u ∧
  γ / 4 ≤ ∫ w, psiInt ((sf r w).1 : R → Q) (E r (sf r w)) (q r) ∂u := by
  intro r; have Y : (fun w => psiInt ((sf r w).1 : R → Q) (E r (sf r w)) (q r)) =
   fun w => ∑ v ∈ (sf r).range, ((sf r) ⁻¹' {v}).indicator
    (fun _ => psiInt (v.1 : R → Q) (E r v) (q r)) w := by
   funext w
   rw [sE (f := fun v => ((sf r) ⁻¹' {v}).indicator (fun _ => psiInt (v.1 : R → Q) (E r v) (q r)) w)
    (sf r w)
    (fun v _ h9 => F7 (fun h => h9 (F6.mp (mem_preimage.mp h)).symm) _)
    (fun h => absurd ((sf r).mem_range_self w) h),
    iM (s := (sf r) ⁻¹' {sf r w}) (mem_preimage.mpr (mem_singleton _)) _]
  have zu : ∀ v ∈ (sf r).range, v ≠ 0 → u ((sf r) ⁻¹' {v}) < ⊤ := fun v _ hv => by
   have X := ((z r).indicator ((sf r).measurableSet_fiber v)).2; rw [fB] at X
   have kp : u ((sf r) ⁻¹' {v}) * ‖v‖ₑ < ⊤ := lt_of_eq_of_lt (by
    rw [u5,← lK,← lI ((sf r).measurableSet_fiber v)]; exact lC fun w => by
     by_cases hω : w ∈ (sf r) ⁻¹' {v} <;>
      simp [hω,show w ∈ (sf r) ⁻¹' {v} → sf r w = v from id]) X
   by_contra ku; rw [E4,top_le_iff] at ku
   rw [ku,ENNReal.top_mul (enorm_ne_zero.mpr hv)] at kp; exact lt_irrefl ⊤ kp
  have kg : ∀ v ∈ (sf r).range, Ig (((sf r) ⁻¹' {v}).indicator
   (fun _ => psiInt (v.1 : R → Q) (E r v) (q r))) u := fun v hv => by
   by_cases Z : v = 0
   · subst Z; simp [kx r]
   · exact (y0 (zu v hv Z).ne).integrable_indicator
      ((sf r).measurableSet_fiber v)
  refine ⟨Y ▸ F8 _ kg,?_⟩
  rw [Y,iJ _ kg]; refine ((D r).2.2.2.2.2 (q r) (kf r) (kA r)).trans_eq ?_
  refine sC rfl fun v hv => ?_
  by_cases Z : v = 0
  · subst Z; simp [kx r]
  · rw [y8 _ ((sf r).measurableSet_fiber v),qM]; rfl
 have ki : Ig (fun w => bG fun o : Fin m → Bool => ‖∑ r : Fin m, bD Q (o r) • sf r w‖) u :=
  (F8 _ fun o _ => (F8 _ fun r _ => (z r).smul (bD Q (o r))).norm).const_mul _
 have k6 : γ / 4 * (m : R) ≤ bG (fun o : Fin m → Bool =>
   ‖∑ r : Fin m, bD Q (o r) • (mY.mpr (z r)).toLp (sf r)‖) := by
  have U := y7 (F8 _ fun r _ => (J r).1) ki hO
  simp only [bG] at U ⊢; rw [iJ _ fun r _ => (J r).1, iK, iJ _
   fun o _ => (F8 _ fun r _ => (z r).smul (bD Q (o r))).norm] at U
  have h1 : γ / 4 * (m : R) ≤ ∑ r : Fin m,
   ∫ w, psiInt ((sf r w).1 : R → Q) (E r (sf r w)) (q r) ∂u := by
   calc γ / 4 * (m : R) = ∑ _ : Fin m, (γ / 4) := by simp [mul_comm]
     _ ≤ _ := sL fun r _ => (J r).2
  refine h1.trans (U.trans_eq ?_)
  congr 1; refine sC rfl fun o _ => ?_; have zD : (∑ r : Fin m, bD Q (o r) • (mY.mpr (z r)).toLp
   (sf r)) =
   (mY.mpr (F8 _ fun r _ => (z r).smul (bD Q (o r)))).toLp
    (fun w => ∑ r : Fin m, bD Q (o r) • sf r w) := by
   rw [lE]; filter_upwards [a1 (G' := bf Q p) u Finset.univ
    (fun r : Fin m => bD Q (o r) • (mY.mpr (z r)).toLp (sf r)),
    (Finset.univ : Finset (Fin m)).eventually_all.mpr (fun r _ => lS (bD Q (o r))
      ((mY.mpr (z r)).toLp (sf r))),
    (Finset.univ : Finset (Fin m)).eventually_all.mpr (fun r _ => (mY.mpr (z r)).coeFn_toLp),
    (mY.mpr (F8 _ fun r _ => (z r).smul (bD Q (o r)))).coeFn_toLp] with w a₁ a₂ a₃ a₄
   exact a₁.trans ((sC rfl fun r hr => by rw [a₂ r hr,pS,a₃ r hr]; rfl).trans a₄.symm)
  have kK : Ig (fun w => ∑ r : Fin m, bD Q (o r) • sf r w) u := F8 _
   fun r _ => (z r).smul (bD Q (o r))
  rw [zD,lT,F3,← ofReal_integral_norm_eq_lintegral_enorm kK,tO (y6 fun _ => nN _)]
 have P := b9 S (by positivity : 0 ≤ γ / (16 * (m : R)))
  M (fun r => (mY.mpr (z r)).toLp (sf r))
  (fun r => ((D r).2.2.1).le)
 have kz : (m : R) * (γ / (16 * (m : R))) = γ / 16 := by field_simp
 rw [kz] at P; have zx : (1 : R) ≤ m := Nat.one_le_cast.mpr ke
 have kk : 0 ≤ p * (m : R) ^ (1 / p) := by positivity
 have kJ : ‖S‖ * p * (m : R) ^ (1 / p) < γ / 8 * (m : R) := by linarith [kc, kk]
 have kE : γ / 16 ≤ γ / 16 * (m : R) := by nlinarith
 linarith [k6, P, kJ, kE]
private lemma cb {K : Type*} [RK K] {p : R} (h6 : 1 < p) [Fact (1 ≤ p)] (S : be K p →L[K] bf K p) :
 ∀ y > 0, ∃ d > 0, ∀ k : ℕ, (bY p d ((S (bl K p k)).1 : R → K)).toReal < y := by
 let m : Measure Unit := Measure.dirac ()
 have a : ∀ g : bf K p, MemLp (fun _ : Unit => g) 1 m := fun g => memLp_const g
 let i : bf K p →L[K] Lp (bf K p) 1 m := LinearMap.mkContinuous
   { toFun := fun g => (a g).toLp (fun _ => g)
     map_add' := fun g1 g2 => by
      rw [lE]; filter_upwards [(a (g1 + g2)).coeFn_toLp, lB ((a g1).toLp _) ((a g2).toLp _),
       (a g1).coeFn_toLp, (a g2).coeFn_toLp] with u h1 h2 h3 h4
      rw [h1,h2,pA,h3,h4]
     map_smul' := fun c g => by
      rw [lE]; filter_upwards [(a (c • g)).coeFn_toLp, lS c ((a g).toLp _),
       (a g).coeFn_toLp] with u h1 h2 h3
      have e : (((c • (a g).toLp _) : Lp _ 1 m) : Unit → _) u = c • g := by rw [h2,pS,h3]
      exact h1.trans e.symm }
   1 (fun g => by rw [u1]; change ‖(a g).toLp _‖ ≤ ‖g‖; rw [lT,F3]; simp [m])
 intro y hγ; obtain ⟨d,hδ,f⟩ := ca m h6 (i.comp S) y hγ; refine ⟨d,hδ,fun k => ?_⟩
 have hk := f k; have b : (i (S (bl K p k)) : Unit → bf K p) () = S (bl K p k) := by
  have h := (a (S (bl K p k))).coeFn_toLp; exact (ae_dirac_iff (p := fun u : Unit =>
   ((a (S (bl K p k))).toLp _ : Unit → _) u = S (bl K p k))
   (DiscreteMeasurableSpace.forall_measurableSet _)).mp h
 simpa [m,integral_dirac,b] using hk
end AnalyticCore
section MainNonembeddings
private lemma cc {K : Type*} [NG K] [MS K] [OpensMeasurableSpace K] {q : ℕ} (hq : 1 ≤ q) {g : R → K}
 (hg : Mb g) :
 (∫⁻ t in Ioi (0 : R), dR uI g t ^ q) ≤ ∫⁻ x, ((‖g x‖₊ : R8) ^ q) ∂uI := v0 <| by
 have hq_pos : (0 : R) < q := cP.mpr (lY z1 hq); have hrep : ∀ u : R8, u ^ q =
  ∫⁻ s in Ioi (0 : R), if ofReal s < u then ofReal ((q : R) * s ^ (q - 1)) else 0 := by
  intro u; have h1 : ∀ a : R, 0 ≤ a →
   (∫⁻ s in Ioo (0 : R) a, ofReal ((q : R) * s ^ (q - 1))) = ofReal (a ^ q) := by
   intro a ha; rcases C5 ha with rfl | f
   · simp [Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hq)]
   have i : IntervalIntegrable (fun s : R => (q : R) * s ^ (q - 1)) volume 0 a :=
    ((continuous_const.mul (continuous_pow (q - 1))).intervalIntegrable 0 a)
   have k : (∫ s in Ioo (0 : R) a, (q : R) * s ^ (q - 1)) = a ^ q := by
    rw [← integral_Ioc_eq_integral_Ioo, ← D0 f.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => by simpa using hasDerivAt_pow q x) i,
     zero_pow (Nat.ne_of_gt (lY z1 hq)), v1]
   rw [← lO (i.1.mono_set Ioo_subset_Ioc_self) ((aR mO).mono fun s hs => gN hq_pos.le
     (pow_nonneg hs.1.le _)), k]
  by_cases l : u = ⊤
  · subst l
    simp only [G0,if_true,ENNReal.top_pow (Nat.ne_of_gt hq)]
    refine (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_).symm
    set a : R := (r : R) + 1; have n : 1 ≤ a := by simp [a]
    calc (r : R8) ≤ ENNReal.ofReal a := by
          rw [← oC]; exact oL (by simp [a])
      _ ≤ ofReal (a ^ q) := oL (le_self_pow₀ n (by omega))
      _ = ∫⁻ s in Ioo (0 : R) a, ofReal ((q : R) * s ^ (q - 1)) := (h1 a (by linarith)).symm
      _ ≤ _ := q1 A9
  · set a := u.toReal
    have hu : u = ENNReal.ofReal a := (oT l).symm; rw [hu, ← G3 tN, ← h1 a tN,
     ← lI mO, ← lI mG]
    refine lC fun s => ?_
    by_cases hs : 0 < s
    · simp only [iM (mem_Ioi.mpr hs),oK hs.le]
      by_cases e : s < a
      · rw [x5 e,iM (mem_Ioo.mpr ⟨hs,e⟩)]
      · rw [x6 e,F7 fun h => e h.2]
    · simp [Ga (show s ∉ Ioi (0 : R) from hs), Ga
       (show s ∉ Ioo (0 : R) a from fun h => hs h.1)]
 calc (∫⁻ t in Ioi (0 : R), dR uI g t ^ q)
   = ∫⁻ t in Ioi (0 : R), ∫⁻ s in Ioi (0 : R), if ofReal s < dR uI g t then
        ofReal ((q : R) * s ^ (q - 1)) else 0 :=
       lC fun t => hrep _
   _ = ∫⁻ s in Ioi (0 : R), ∫⁻ t in Ioi (0 : R), if ofReal s < dR uI g t then
        ofReal ((q : R) * s ^ (q - 1)) else 0 :=
       q3 (Measurable.ite (mV (m2.ennreal_ofReal) ((ab _ _).comp m1))
        ((mK.mul (m2.pow_const _)).ennreal_ofReal)
        mK).aemeasurable
   _ = ∫⁻ s in Ioi (0 : R), ofReal ((q : R) * s ^ (q - 1)) *
       uI {x : R | ofReal s < (‖g x‖₊ : R8)} := by
       refine lG mG fun s hs => ?_
       set d := uI {x : R | ofReal s < (‖g x‖₊ : R8)}; have b : d ≠ ⊤ := mT _ _
       have o : (∫⁻ t in Ioi (0 : R), if ofReal s < dR uI g t then ofReal ((q : R) * s ^ (q - 1))
         else 0) =
        ∫⁻ _ in Ioo (0 : R) d.toReal, ofReal ((q : R) * s ^ (q - 1)) := by
        rw [← lI mG,← lI mO]; refine lC fun t => ?_; by_cases ht : 0 < t
        · simp only [iM (mem_Ioi.mpr ht),ai]
          by_cases c : t < d.toReal
          · have p : ofReal t < d := by
             rw [← oT b]; exact (oJ (ht.trans c)).mpr c
            rw [x5 p,iM (mem_Ioo.mpr ⟨ht,c⟩)]
          · have j : ¬ ofReal t < d := by
             rw [← oT b]; exact E4.mpr (oL (E4.mp c))
            rw [x6 j,F7 fun h => c h.2]
        · simp [Ga (show t ∉ Ioi (0 : R) from ht), Ga
           (show t ∉ Ioo (0 : R) d.toReal from fun h => ht h.1)]
       rw [o,lK,vO,v1,oT b]
   _ = ∫⁻ x, ((‖g x‖₊ : R8) ^ q) ∂uI := by
       have m : Mb fun x : R => (‖g x‖₊ : R8) := hg.nnnorm.coe_nnreal_ennreal
       have v : ∀ s ∈ Ioi (0 : R), ofReal ((q : R) * s ^ (q - 1)) * uI
         {x : R | ofReal s < (‖g x‖₊ : R8)} =
        ∫⁻ x, (if ofReal s < (‖g x‖₊ : R8) then
         ofReal ((q : R) * s ^ (q - 1)) else 0) ∂uI := fun s _ => by
        rw [← lintegral_indicator_const (mV mK m)]; exact lC fun x => by
         by_cases h : ofReal s < (‖g x‖₊ : R8) <;> simp [h]
       rw [lG mG v, q3 (Measurable.ite (mV (m1.ennreal_ofReal) (m.comp m2))
         ((mK.mul (m1.pow_const _)).ennreal_ofReal)
         mK).aemeasurable]
       exact lC fun x => (hrep _).symm
private def cd {K : Type*} [NG K] (j : ℤ) (g : R → K) : Set R :=
 {t : R | (2 : R) ^ j < ‖g t‖ ∧ ‖g t‖ ≤ (2 : R) ^ (j + 1)}
private noncomputable def ce {K : Type*} [NG K] (j : ℤ) (g : R → K) : R := (uI (cd j g)).toReal
private lemma cf {K : Type*} [NG K] (j : ℤ) (g : R → K) : ce j g ∈ Icc (0 : R) 1 := by
 refine ⟨tN,?_⟩
 have h1 : uI (cd j g) ≤ 1 := (mM (sU _)).trans_eq (by
   simp [unitIntervalMeasure,Real.volume_Ioo])
 exact (tM q9 h1).trans_eq Gc
private lemma cg {K : Type*} [RK K] {p : R} [Fact (1 ≤ p)] (g : bf K p) (S : Finset ℤ) :
 ∑ j ∈ S, (2 : R) ^ j * (ce j (g.1 : R → K)) ^ (1 / p) ≤ (2 / p) * ‖g‖ := by
 have a : 0 < p := lY z1 (Fact.out : 1 ≤ p); have e : (S : Set ℤ).PairwiseDisjoint
  (fun j : ℤ => Ioc ((2 : R) ^ (j - 1)) ((2 : R) ^ j)) := by
  intro j₁ _ j₂ _ i; rcases lt_or_gt_of_ne i with m | l
  · exact dL.mpr fun s h1 h2 => E4.mpr
     (h1.2.trans (A3 (by norm_num) (by omega))) h2.1
  · exact dL.mpr fun s h1 h2 => E4.mpr
     (h2.2.trans (A3 (by norm_num) (by omega))) h1.1
 have hE : ofReal ((p / 2) * ∑ j ∈ S, (2 : R) ^ j * (ce j (g.1 : R → K)) ^ (1 / p)) ≤
  eN uI p 1 (g.1 : R → K) := by
  rw [ar uI a, show (p / 2) * (∑ j ∈ S, (2 : R) ^ j * (ce j (g.1 : R → K)) ^ (1 / p)) =
    p * ∑ j ∈ S, ((2 : R) ^ j - (2 : R) ^ (j - 1)) * (ce j (g.1 : R → K)) ^ (1 / p) by
    rw [show p / 2 = p * 2⁻¹ by ring,u4,sM]
    congr 1; refine sC rfl fun j _ => ?_
    have k : (2 : R) ^ j - (2 : R) ^ (j - 1) = 2⁻¹ * (2 : R) ^ j := by
     rw [zpow_sub₀ (by norm_num),zpow_one]; ring
    rw [k,u4],
   oM a.le]
  refine F5 ?_ _
  have b : ∀ j : ℤ, 0 < (2 : R) ^ j - (2 : R) ^ (j - 1) := fun j =>
   sub_pos.mpr (zpow_lt_zpow_right₀ (by norm_num) (by omega))
  calc ofReal (∑ j ∈ S, ((2 : R) ^ j - (2 : R) ^ (j - 1)) * (ce j (g.1 : R → K)) ^ (1 / p))
    = ∑ j ∈ S, ofReal (((2 : R) ^ j - (2 : R) ^ (j - 1)) * (ce j (g.1 : R → K)) ^ (1 / p)) :=
        q0 fun j _ => gN (b j).le (rP tN _)
    _ ≤ ∑ j ∈ S, ∫⁻ s in Ioc ((2 : R) ^ (j - 1)) ((2 : R) ^ j), uI {t : R | ofReal s <
         (‖(g.1 : R → K) t‖₊ : R8)} ^ (1 / p) := by
        refine sL fun j _ => ?_
        have d : ofReal (((2 : R) ^ j - (2 : R) ^ (j - 1)) * (ce j (g.1 : R → K)) ^ (1 / p)) =
         ∫⁻ _ in Ioc ((2 : R) ^ (j - 1)) ((2 : R) ^ j), uI (cd j (g.1 : R → K)) ^ (1 / p) := by
         rw [lK,vC,oM (b j).le,u5,ce,← oW tN (oD.mpr a).le,oT (mT _ _)]
        rw [d]; refine q2 measurableSet_Ioc fun s hs => eR (mM fun t ht => ?_) (oD.mpr a).le
        have c : 0 < s := lt_trans (by positivity) hs.1
        refine pM.mpr ?_
        rw [← oC,x0]; exact (oK c.le).mpr (hs.2.trans_lt ht.1)
    _ = ∫⁻ s in ⋃ j ∈ S, Ioc ((2 : R) ^ (j - 1)) ((2 : R) ^ j), uI {t : R | ofReal s <
         (‖(g.1 : R → K) t‖₊ : R8)} ^ (1 / p) :=
        (G7 e (fun _ _ => measurableSet_Ioc) _).symm
    _ ≤ _ := q1 fun s hs => by
        simp only [uM] at hs; obtain ⟨j,_,hj⟩ := hs
        exact mem_Ioi.mpr (lt_trans (by positivity) hj.1)
 have h := tM g.2.ne hE; have f : 0 ≤ ∑ j ∈ S, (2 : R) ^ j * ce j (g.1 : R → K) ^ (1 / p) :=
  sG fun j _ => gN (by positivity)
   (rP (cf j _).1 _)
 rw [tO (gN (by positivity) f),← LS.nd] at h
 exact (le_div_iff₀' (v4 a zero_lt_two)).mpr h |>.trans_eq (by field_simp)
private lemma ch {Q : Type*} [NG Q] (J : ℕ) (g : R → Q) {t : R} (ht : ‖g t‖ ≤ (2 : R) ^ (J : ℤ)) :
 g t = {x : R | ‖g x‖ ≤ (2 : R) ^ (-(J : ℤ))}.indicator g t +
  ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), (cd j g).indicator g t := by
 by_cases c : ‖g t‖ ≤ (2 : R) ^ (-(J : ℤ))
 · rw [iM (s := {x | ‖g x‖ ≤ (2 : R) ^ (-(J : ℤ))}) c g, sZ fun j hj => F7 (s := cd j g)
     (fun h => E4.mpr (c.trans (A3 (by norm_num) (mJ.mp hj).1)) h.1) g, u0]
 · have l : (2 : R) ^ (-(J : ℤ)) < ‖g t‖ := lt_of_not_ge c
   rw [F7 (s := {x | ‖g x‖ ≤ (2 : R) ^ (-(J : ℤ))}) c g,zero_add]
   have i : ∃ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), t ∈ cd j g := by
    have e : ∀ K : ℕ, ‖g t‖ ≤ (2 : R) ^ (-(J : ℤ) + (K : ℤ)) →
     ∃ j ∈ Finset.Ico (-(J : ℤ)) (-(J : ℤ) + (K : ℤ)), t ∈ cd j g := by
     intro K; induction K with
     | zero => intro h; simp only [Nat.cast_zero,u0] at h; linarith
     | succ k ih =>
      intro h; by_cases hk : ‖g t‖ ≤ (2 : R) ^ (-(J : ℤ) + (k : ℤ))
      · obtain ⟨j,hj,a⟩ := ih hk
        exact ⟨j, mJ.mpr ⟨(mJ.mp hj).1, (mJ.mp hj).2.trans (by omega)⟩, a⟩
      · refine ⟨-(J : ℤ) + (k : ℤ), mJ.mpr ⟨by omega,by omega⟩, not_le.mp hk, ?_⟩
        simpa [add_assoc] using h
    obtain ⟨j,hj,a⟩ := e (2 * J) (by
     convert ht using 2; push_cast; ring)
    refine ⟨j,?_,a⟩
    convert hj using 2; push_cast; ring
   obtain ⟨j₀,d,b⟩ := i; rw [sE (f := fun j => (cd j g).indicator g t) j₀
    (fun j _ m => F7 (s := cd j g) (fun a => by
     rcases lt_or_gt_of_ne m with n | l
     · exact E4.mpr (a.2.trans (A3 (by norm_num) (by omega))) b.1
     · exact E4.mpr (b.2.trans (A3 (by norm_num) (by omega))) a.1) g)
    (fun h => absurd d h), iM b g]
private noncomputable def ci (p : R) {M : ℕ} (r : Fin M) : R :=
 if p < 2 then 1 else ((r.1 : R) + 1) ^ (-(1 / 2 : R))
private noncomputable def cj (p : R) (M : ℕ) : R := if p < 2 then (M : R) ^ (1 / p) else br M
private noncomputable def ck (p : R) : R := if p < 2 then sqrt (p / (2 - p)) else 4
private lemma cl (p : R) {M : ℕ} (r : Fin M) : ci p r ∈ Ioc (0 : R) 1 := by
 dsimp [ci]; split_ifs
 · exact ⟨z1,v9⟩
 · exact ⟨by positivity, rG
    (by linarith [cA (α := R) r.1])
    (by norm_num)⟩
private lemma cm {p : R} (hp : 1 ≤ p) {M : ℕ} (hM : 1 ≤ M) : 1 ≤ cj p M := by
 dsimp [cj]; split_ifs
 · exact one_le_rpow (by exact_mod_cast hM) (by positivity)
 · exact bt hM
private lemma cn {p : R} (hp : 1 < p) : 0 < ck p := by
 dsimp [ck]; split_ifs with h
 · exact sqrt_pos.mpr (v4 (z1.trans hp) (sub_pos.mpr h))
 · norm_num
private lemma co (K : Type*) [RK K] {p : R} [Fact (1 ≤ p)] (h7 : p ≤ 2) {M : ℕ} (idx : Fin M → ℕ)
 (h6 : Function.Injective idx)
 (s : Fin M → Bool) :
 cj p M ≤ ‖∑ r : Fin M, (ci p r : K) • (bD K (s r) • bl K p (idx r))‖ := by
 by_cases b : p < 2
 · simp only [cj,ci,x5 b,RCLike.ofReal_one,one_smul]
   set A : Finset ℕ := Finset.univ.image idx; let sf : ℕ → K := fun k =>
    if h : ∃ r : Fin M, idx r = k then bD K (s h.choose) else 1
   have d : (∑ r : Fin M, bD K (s r) • bl K p (idx r)) = ∑ k ∈ A, sf k • bl K p k := by
    rw [B6 fun _ _ _ _ h => h6 h]; exact sC rfl fun r _ => by
     have c : ∃ j : Fin M, idx j = idx r := ⟨r,rfl⟩; simp only [sf,x7 c,h6 c.choose_spec]
   rw [d, bq K p A sf fun k _ => by dsimp [sf]; split_ifs <;> simp [bE], cJ _ h6, cF]
   exact le_mul_of_one_le_left (by positivity) (Fact.out : 1 ≤ p)
 · have a : p = 2 := v8 h7 (E4.mp b)
   subst a; simp only [cj,ci,lt_irrefl,if_false]; exact bv K idx h6 (fun r => bD K (s r))
    (fun r => bE K (s r))
private lemma cp (K : Type*) [RK K] {p : ℝ} (h9 : 1 < p) (hh : p < 2) {M : ℕ} (hM : 1 ≤ M) {R A : ℝ}
 (hR : 0 ≤ R) (h8 : 0 ≤ A)
 (h : Fin M → ℝ → K) (hm : ∀ r, Mb (h r))
 (E : Fin M → Set ℝ) (hμE : ∀ r, uI (E r) ≤ ofReal A)
 (h6 : ∀ r t, t ∉ E r → h r t = 0) (h7 : ∀ r t, ‖h r t‖ ≤ R) :
 bG (fun s => (eN uI p 1 (fun t => ∑ r : Fin M, bD K (s r) * h r t)).toReal) ≤
  sqrt (p / (2 - p)) * (min 1 ((M : ℝ) * A)) ^ (1 / p - 1 / 2) * sqrt (M : ℝ) * R * sqrt A := by
 have m : 0 < p := z1.trans h9; set B : ℝ := min 1 ((M : ℝ) * A); rcases C5 h8 with n | k
 · have u : ∀ s : Fin M → Bool, eN uI p 1
    (fun t => ∑ r : Fin M, bD K (s r) * h r t) = 0 := fun s => by
    have L : (fun t => ∑ r : Fin M, bD K (s r) * h r t) =ᵐ[uI] 0 := by
     have hr : ∀ r : Fin M, ∀ᵐ t ∂uI, h r t = 0 := fun r => ae_iff.mpr
      (mA (fun t ht => by_contra fun hn => ht (h6 r t hn))
       (nonpos_iff_eq_zero.mp (by simpa [← n] using hμE r)))
     filter_upwards [ae_all_iff.mpr hr] with t ht
     simp [ht]
    rw [ak p 1 L,am]
   simp [← n,u,bI M (0 : ℝ)]
 have b : 0 < B := lt_min z1 (u7 (cP.mpr hM) k); set U : Set ℝ := ⋃ r : Fin M, E r
 have C : uI U ≤ ofReal B := by
  rcases min_cases 1 ((M : ℝ) * A) with ⟨hB,_⟩ | ⟨hB,_⟩
  · rw [show B = 1 from hB,o1]
    exact (mM (sU _)).trans_eq (by simp [unitIntervalMeasure,Real.volume_Ioo])
  · rw [show B = (M : ℝ) * A from hB]
    exact ((q6 uI E).trans ((sL fun r _ => hμE r).trans_eq (by
      simp [ENNReal.ofReal_mul (Nat.cast_nonneg M)])))
 let Z : (Fin M → Bool) → ℝ → K := fun s t => ∑ r : Fin M, bD K (s r) * h r t
 have w : ∀ s, Mb (Z s) := fun s => sP Finset.univ fun r _ => (hm r).const_mul _
 have d : (∫⁻ t in Ioo (0 : ℝ) B, ofReal (t ^ (1 / p - 1)) ^ (2 : ℝ)) =
  ofReal ((p / (2 - p)) * B ^ (2 / p - 1)) := by
  have D : 0 < 2 / p - 1 := by rw [sub_pos,lt_div_iff₀ m]; linarith
  have j : (∫⁻ t in Ioo (0 : ℝ) B, ofReal (t ^ (1 / p - 1)) ^ (2 : ℝ)) =
   ∫⁻ t in Ioo (0 : ℝ) B, ofReal (t ^ ((2 / p - 1) - 1)) :=
   lG mO fun t ht => by rw [oW (rP ht.1.le _) z2,← rM ht.1.le]; congr 2; ring
  rw [j]; have h1 := bh (oD.mpr D) b
  have P : 1 / (1 / (2 / p - 1)) = 2 / p - 1 := one_div_one_div _
  have O : 1 / (2 / p - 1) = p / (2 - p) := by field_simp
  rwa [P,O] at h1
 have i : ∀ s, (eN uI p 1 (Z s)).toReal ≤ sqrt (p / (2 - p)) * B ^ (1 / p - 1 / 2) *
   sqrt (∫ t, ‖Z s t‖ ^ 2 ∂uI) := by
  intro s; have l : U.indicator (Z s) = Z s := by
   ext t; by_cases ht : t ∈ U
   · exact iM ht (Z s)
   · rw [F7 ht (Z s)]
     exact (sZ fun r _ => by rw [h6 r t (fun h => ht (uM.mpr ⟨r,h⟩)),u3]).symm
  have h1 : eN uI p 1 (Z s) ≤ bY p B (Z s) := by
   conv_lhs => rw [← l]
   exact b1 p b.le (Z s) C
  have v := Gm (volume.restrict (Ioo (0 : ℝ) B))
   Real.HolderConjugate.two_two
   (f := fun t : ℝ => ofReal (t ^ (1 / p - 1)))
   (g := dR uI (Z s))
   ((E7.pow_const (1 / p - 1)).ennreal_ofReal.aemeasurable)
   (ab uI (Z s)).aemeasurable
  dsimp [Pi.mul_apply] at v; rw [bY] at h1; rw [d] at v; have N : (∫⁻ t in Ioo (0 : ℝ) B, dR uI
   (Z s) t ^ (2 : ℝ)) ≤
   ofReal (∫ t, ‖Z s t‖ ^ 2 ∂uI) := by
   calc _ ≤ ∫⁻ t in Ioi (0 : ℝ), dR uI (Z s) t ^ (2 : ℕ) := by
         simpa using q1 (A9 : Ioo (0 : ℝ) B ⊆ Ioi 0)
     _ ≤ ∫⁻ x, ((‖Z s x‖₊ : R8) ^ (2 : ℕ)) ∂uI := cc (by omega) (w s)
     _ = ofReal (∫ t, ‖Z s t‖ ^ 2 ∂uI) := by
         have a : Ig (fun t => ‖Z s t‖ ^ 2) uI := Integrable.of_bound
          ((w s).norm.pow_const 2).aestronglyMeasurable (((M : ℝ) * R) ^ 2) (aA _ fun t => by
            rw [rN (v7 _)]; refine A4 (nN _) ?_ 2
            calc ‖Z s t‖ ≤ ∑ r : Fin M, ‖bD K (s r) * h r t‖ := nS _ _
              _ ≤ ∑ _ : Fin M, R := sL fun r _ => by
                  rw [y1,bE,u1]; exact h7 r t
              _ = (M : ℝ) * R := by simp)
         refine (lC fun x => ?_).trans
          (lO a (aA _ fun _ => v7 _)).symm
         rw [G3 (nN _),← x0,oC,← ENNReal.rpow_two]
  have F := h1.trans (v.trans (F5 (eR N (by norm_num)) _))
  have H := tM (eM (ENNReal.rpow_ne_top_of_nonneg (by norm_num) oF)
   (ENNReal.rpow_ne_top_of_nonneg (by norm_num) oF)) F
  refine H.trans_eq ?_
  rw [tU, ← tR, ← tR, tO (by positivity), tO (y6 fun _ => v7 _),
   F9 (by positivity) (by positivity), ← rM b.le,
   show (2 / p - 1) * (1 / 2 : ℝ) = 1 / p - 1 / 2 by ring]
  simp [Real.sqrt_eq_rpow,one_div]
 have e : bG (fun s => ∫ t, ‖Z s t‖ ^ 2 ∂uI) ≤ (M : ℝ) * R ^ 2 * A := by
  have a : ∀ s, Ig (fun t => ‖Z s t‖ ^ 2) uI := fun s => Integrable.of_bound
   ((w s).norm.pow_const 2).aestronglyMeasurable (((M : ℝ) * R) ^ 2) (aA _ fun t => by
     rw [rN (v7 _)]; exact A4 (nN _)
      ((nS _ _).trans ((sL (g := fun _ => R) fun r _ =>
       (norm_mul_le _ _).trans (by rw [bE,u1]; exact h7 r t)).trans_eq
        (by simp [Finset.sum_const,nsmul_eq_mul]))) 2)
  have o : bG (fun s => ∫ t, ‖Z s t‖ ^ 2 ∂uI) = ∫ t, (∑ r : Fin M, ‖h r t‖ ^ 2) ∂uI := by
   rw [bG,← iJ _ fun s _ => a s,← iK]; exact integral_congr_ae (aA _ fun t => bT K fun r => h r t)
  have c : ∀ r, Ig (fun t => ‖h r t‖ ^ 2) uI := fun r => Integrable.of_bound
   ((hm r).norm.pow_const 2).aestronglyMeasurable (R ^ 2) (aA _ fun t => by
     rw [rN (v7 _)]; exact A4 (nN _) (h7 r t) 2)
  rw [o,iJ _ fun r _ => c r]
  calc (∑ r : Fin M, ∫ t, ‖h r t‖ ^ 2 ∂uI)
    ≤ ∑ _ : Fin M, R ^ 2 * A := by
        refine sL fun r _ => ?_
        have z : (∫⁻ t, ofReal (‖h r t‖ ^ 2) ∂uI) ≤ ofReal (R ^ 2 * A) := by
         calc _ ≤ ∫⁻ t, (E r).indicator (fun _ => ofReal (R ^ 2)) t
               ∂uI := lM fun t => by
               by_cases ht : t ∈ E r
               · rw [iM ht]
                 exact oL
                  (A4 (nN _) (h7 r t) 2)
               · simp [ht,h6 r t ht]
           _ ≤ ofReal (R ^ 2) * uI (E r) := by
               obtain ⟨V,G,J,y⟩ := exists_measurable_superset uI (E r)
               calc _ ≤ ∫⁻ t, V.indicator (fun _ => ofReal (R ^ 2)) t
                     ∂uI :=
                     lM fun t => by
                      by_cases q : t ∈ E r
                      · simp [Set.indicator_of_mem q,Set.indicator_of_mem (G q)]
                      · simp [Set.indicator_of_notMem q]
                 _ = _ := by rw [lintegral_indicator_const J,y]
           _ ≤ ofReal (R ^ 2 * A) := by
               rw [oM (v7 R)]; exact F5 (hμE r) _
        rw [← lO (c r) (aA _ fun _ => v7 _)] at z; exact (j3 (by positivity)).mp z
    _ = (M : ℝ) * R ^ 2 * A := by simp [mul_assoc]
 set C₀ := sqrt (p / (2 - p)) * B ^ (1 / p - 1 / 2)
 calc bG (fun s => (eN uI p 1 (Z s)).toReal)
   ≤ bG (fun s => C₀ * sqrt (∫ t, ‖Z s t‖ ^ 2 ∂uI)) := bL i
   _ = C₀ * bG (fun s => sqrt (∫ t, ‖Z s t‖ ^ 2 ∂uI)) := by
       simp [bG,Finset.mul_sum,mul_left_comm]
   _ ≤ C₀ * sqrt (bG fun s => ∫ t, ‖Z s t‖ ^ 2 ∂uI) := gL
        (bO fun _ => y6 fun _ => v7 _) (by positivity)
   _ ≤ C₀ * sqrt ((M : ℝ) * R ^ 2 * A) := gL (A1 e) (by positivity)
   _ = C₀ * sqrt (M : ℝ) * R * sqrt A := by
       rw [sqrt_mul (by positivity),sqrt_mul (cA M),sqrt_sq hR]
       ring
private lemma cq {A B : R} (h6 : 0 < A) (h7 : A ≤ B) :
 (∫⁻ t in Ico A B, ofReal (t ^ (1 / (2 : R) - 1)) ^ (2 : R)) = ofReal (log (B / A)) := by
 rcases C5 h7 with rfl | a
 · simp [div_self h6.ne']
 have hc : (∫⁻ t in Ico A B, ofReal (t ^ (1 / (2 : R) - 1)) ^ (2 : R)) =
  ∫⁻ t in Ioo A B, ofReal t⁻¹ := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]; refine lG mO fun t ht => ?_
  have b : 0 < t := h6.trans ht.1; have h1 : ofReal (t ^ (1 / (2 : R) - 1)) ^ (2 : R) =
   ofReal ((t ^ (1 / (2 : R) - 1)) ^ (2 : R)) :=
   oW (rP b.le _) z2
  have h2 : (t ^ (1 / (2 : R) - 1)) ^ (2 : R) = t⁻¹ := by
   rw [← rM b.le,show (1 / 2 - 1 : R) * 2 = -1 by norm_num,Real.rpow_neg_one]
  exact h1.trans (x8 ofReal h2)
 have c : IntervalIntegrable (fun t : R => t⁻¹) volume A B :=
  ContinuousOn.intervalIntegrable fun t ht => by
   rw [uIcc_of_le a.le] at ht; exact (continuousAt_inv₀ (h6.trans_le ht.1).ne').continuousWithinAt
 rw [hc, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← lO c.1
   ((aR measurableSet_Ioc).mono fun t ht => inv_nonneg.mpr (h6.trans ht.1).le),
  ← D0 a.le, integral_inv_of_pos h6 (h6.trans a)]
private lemma cr {A : R} (h6 : 0 < A) :
 (∫⁻ t in Ioo (0 : R) A, ofReal (t ^ (1 / (2 : R) - 1)) ^ (4 / 3 : R)) =
  ofReal (3 * A ^ (1 / 3 : R)) := by
 have hc : (∫⁻ t in Ioo (0 : R) A, ofReal (t ^ (1 / (2 : R) - 1)) ^ (4 / 3 : R)) =
  ∫⁻ t in Ioo (0 : R) A, ofReal (t ^ (1 / (3 : R) - 1)) :=
  lG mO fun t ht => by
   have h1 : ofReal (t ^ (1 / (2 : R) - 1)) ^ (4 / 3 : R) =
    ofReal ((t ^ (1 / (2 : R) - 1)) ^ (4 / 3 : R)) :=
    oW (rP ht.1.le _) (by norm_num)
   rw [h1,← rM ht.1.le]; congr 2; norm_num
 rw [hc,bh (by norm_num : (0 : R) < 3) h6]
private lemma ct {K : Type*} [RK K] {A B : R} (h6 : 0 < A) (h7 : A ≤ B) {U : Set R}
 (hμU : uI U ≤ ofReal B)
 {g : R → K} (hh : Mb g) (hU : U.indicator g = g)
 (h9 : Ig (fun t => ‖g t‖ ^ 2) uI)
 (h8 : Ig (fun t => ‖g t‖ ^ 4) uI) :
 (eN uI 2 1 g).toReal ≤ (3 : R) ^ (3 / 4 : R) * A ^ (1 / 4 : R) * (∫ t, ‖g t‖ ^ 4 ∂uI) ^ (1 / 4 : R)
   +
  sqrt (log (B / A)) * sqrt (∫ t, ‖g t‖ ^ 2 ∂uI) := by
 have b : 0 < B := h6.trans_le h7; have h1 : eN uI 2 1 g ≤ bY 2 B g := by
  conv_lhs => rw [← hU]
  exact b1 2 b.le g hμU
 have e : Ioo (0 : R) B = Ioo 0 A ∪ Ico A B := (Ioo_union_Ico_eq_Ioo h6 h7).symm
 have h : Disjoint (Ioo (0 : R) A) (Ico A B) := dL.mpr fun _ h₁ h₂ => not_lt_of_ge h₂.1 h₁.2
 have i : (4 / 3 : R).HolderConjugate 4 := by rw [holderConjugate_iff]; norm_num
 have f : Mb fun t : R => ofReal (t ^ (1 / (2 : R) - 1)) :=
  (E7.pow_const (1 / (2 : R) - 1)).ennreal_ofReal
 have m := Gm (volume.restrict (Ioo 0 A)) i f.aemeasurable
  (ab uI g).aemeasurable
 have o := Gm (volume.restrict (Ico A B))
  Real.HolderConjugate.two_two
  f.aemeasurable (ab uI g).aemeasurable
 have a : ∀ (q : ℕ), 1 ≤ q → Ig (fun t => ‖g t‖ ^ q) uI → (∫⁻ t in Ioi (0 : R), dR uI g t ^ (q : R))
  ≤ ofReal (∫ t, ‖g t‖ ^ q ∂uI) := fun q hq hi => by
  simp_rw [ENNReal.rpow_natCast]; refine (cc hq hh).trans_eq ?_
  rw [lO hi (aA _ fun _ => by positivity)]
  refine lC fun t => ?_
  rw [G3 (nN _),ofReal_norm,F4]
 have k : (∫⁻ t in Ioo (0 : R) A, dR uI g t ^ (4 : R)) ≤ ofReal (∫ t, ‖g t‖ ^ 4 ∂uI) :=
  (q1 A9).trans (by simpa using a 4 (by omega) h8)
 have n : (∫⁻ t in Ico A B, dR uI g t ^ (2 : R)) ≤ ofReal (∫ t, ‖g t‖ ^ 2 ∂uI) :=
  (q1 (show Ico A B ⊆ Ioi (0 : R) from fun _ ht => h6.trans_le ht.1)).trans
   (by simpa using a 2 (by omega) h9)
 have r : (∫⁻ t in Ioo (0 : R) A, ofReal (t ^ (1 / (2 : R) - 1)) * dR uI g t) ≤
  ofReal ((3 : R) ^ (3 / 4 : R) * A ^ (1 / 4 : R) * (∫ t, ‖g t‖ ^ 4 ∂uI) ^ (1 / 4 : R)) := by
  refine m.trans ?_
  rw [cr h6]; refine (F5 (eR k (by positivity)) _).trans_eq ?_
  have c : 0 ≤ ∫ t, ‖g t‖ ^ 4 ∂uI := y6 fun _ => by positivity
  rw [oW (by positivity) (by norm_num), oW c (by norm_num), ← oM (by positivity),
   F9 (by norm_num) (by positivity), ← rM h6.le]
  norm_num
 have l : (∫⁻ t in Ico A B, ofReal (t ^ (1 / (2 : R) - 1)) * dR uI g t) ≤
  ofReal (sqrt (log (B / A)) * sqrt (∫ t, ‖g t‖ ^ 2 ∂uI)) := by
  refine o.trans ?_
  rw [cq h6 h7]; refine (F5 (eR n (by positivity)) _).trans_eq ?_
  have p : 0 ≤ log (B / A) := Real.log_nonneg ((one_le_div h6).mpr h7)
  have d : 0 ≤ ∫ t, ‖g t‖ ^ 2 ∂uI := y6 fun _ => by positivity
  rw [oW p (by norm_num),oW d (by norm_num),← oM (by positivity),rQ,rQ]
 have j : eN uI 2 1 g ≤ ofReal ((3 : R) ^ (3 / 4 : R) * A ^ (1 / 4 : R) * (∫ t, ‖g t‖ ^ 4 ∂uI) ^
   (1 / 4 : R) +
  sqrt (log (B / A)) * sqrt (∫ t, ‖g t‖ ^ 2 ∂uI)) := by
  refine h1.trans ?_
  dsimp [bY]; rw [e, lintegral_union measurableSet_Ico h, oA (gN (by positivity)
    (rP (y6 fun _ => by positivity) _)) (by positivity)]
  exact u9 r l
 exact (tM oF j).trans_eq
  (tO (add_nonneg (gN (by positivity)
   (rP (y6 fun _ => by positivity) _)) (by positivity)))
private lemma cu {R A H : ℝ} (hR : 0 ≤ R) (h6 : 0 < A) (hH : 0 ≤ H) : (3 : ℝ) ^ (3 / 4 : ℝ) * A ^
 (1 / 4 : ℝ) * (3 * H ^ 2 * R ^ 4 * A) ^ (1 / 4 : ℝ) = 3 * R * sqrt A * sqrt H := by
 rw [F9 (by positivity) h6.le, F9 (by positivity) (by positivity), F9 (by norm_num) (v7 H),
  ← rC H 2, ← rM hH,
  ← rC R 4, ← rM hR,
  show (2 : ℕ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
  show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, j9, rQ,
  rQ]
 have h3 : (3 : ℝ) ^ (3 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) = 3 := by rw [← rA (by norm_num)]; norm_num
 have hA : A ^ (1 / 4 : ℝ) * A ^ (1 / 4 : ℝ) = A ^ (1 / 2 : ℝ) := by rw [← rA h6]; norm_num
 calc (3 : ℝ) ^ (3 / 4 : ℝ) * A ^ (1 / 4 : ℝ) *
       ((3 : ℝ) ^ (1 / 4 : ℝ) * H ^ (1 / 2 : ℝ) * R * A ^ (1 / 4 : ℝ))
   = ((3 : ℝ) ^ (3 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) * R *
       (A ^ (1 / 4 : ℝ) * A ^ (1 / 4 : ℝ)) * H ^ (1 / 2 : ℝ) := by ring
   _ = _ := by rw [h3,hA]
private lemma cv {K : Type*} [RK K] {R A : ℝ} (hR : 0 ≤ R) (h8 : 0 < A) {f : ℝ → K} (h9 : Mb f)
 {E : Set ℝ}
 (hμE : uI E ≤ ofReal A) (h7 : ∀ t, t ∉ E → f t = 0)
 (h6 : ∀ t, ‖f t‖ ≤ R) (q : ℕ) (hq : 1 ≤ q) :
 Ig (fun t => ‖f t‖ ^ q) uI ∧ ∫ t, ‖f t‖ ^ q ∂uI ≤ R ^ q * A := by
 have hi : Ig (fun t => ‖f t‖ ^ q) uI := Integrable.of_bound
  (h9.norm.pow_const q).aestronglyMeasurable (R ^ q) (aA _ fun t => by
    rw [rN (pow_nonneg (nN _) _)]; exact A4 (nN _) (h6 t) q)
 refine ⟨hi,?_⟩
 obtain ⟨V,c,d,a⟩ := exists_measurable_superset uI E; have b : (∫⁻ t, ofReal (‖f t‖ ^ q) ∂uI) ≤
  ofReal (R ^ q * A) := by
  have e : ∀ t, ofReal (‖f t‖ ^ q) ≤ V.indicator (fun _ => ofReal (R ^ q)) t := fun t => by
   by_cases ht : t ∈ V
   · rw [iM ht]
     exact oL (A4 (nN _) (h6 t) q)
   · rw [F7 ht,h7 t (fun h => ht (c h)),y2,zero_pow (Nat.pos_iff_ne_zero.mp hq),oZ]
  refine (lM e).trans ?_
  rw [lI d,lK,a,oM (pow_nonneg hR q)]; exact F5 hμE _
 rw [← lO hi (aA _ fun _ => pow_nonneg (nN _) _)] at b; exact (j3 (gN (pow_nonneg hR q) h8.le)).mp b
private lemma cw (K : Type*) [RK K] {M : ℕ} {R A : ℝ} {w : Fin M → ℝ} (h9 : ∀ r, 0 ≤ w r)
 (h7 : ∑ r : Fin M, w r ^ 2 = br M)
 {h : Fin M → ℝ → K}
 (h6 : ∀ r, Ig (fun t => ‖h r t‖ ^ 4) uI ∧ ∫ t, ‖h r t‖ ^ 4 ∂uI ≤ R ^ 4 * A)
 (h8 : ∀ s : Fin M → Bool, Ig (fun t => ‖∑ r : Fin M, bD K (s r) * ((w r : K) * h r t)‖ ^ 4) uI) :
 bG (fun s : Fin M → Bool => ∫ t, ‖∑ r : Fin M, bD K (s r) * ((w r : K) * h r t)‖ ^ 4 ∂uI) ≤
  3 * br M ^ 2 * R ^ 4 * A := by
 let Z : (Fin M → Bool) → ℝ → K := fun s t => ∑ r : Fin M, bD K (s r) * ((w r : K) * h r t)
 change bG (fun s => ∫ t, ‖Z s t‖ ^ 4 ∂uI) ≤ _; dsimp [bG]; rw [← iJ _ fun s _ => h8 s,← iK]
 have e : ∀ t, ((2 : ℝ) ^ M)⁻¹ * (∑ s : Fin M → Bool, ‖Z s t‖ ^ 4) ≤
  3 * br M * ∑ r : Fin M, w r ^ 2 * ‖h r t‖ ^ 4 := fun t => by
  have hk : ((2 : ℝ) ^ M)⁻¹ * (∑ s, ‖Z s t‖ ^ 4) ≤
   3 * (∑ r : Fin M, w r ^ 2 * ‖h r t‖ ^ 2) ^ 2 := by
   refine (bU K fun r => (w r : K) * h r t).trans_eq ?_
   exact x8 (3 * · ^ 2) (sC rfl fun r _ => by rw [y1,rO,aN (h9 r),mul_pow])
  have d : (∑ r : Fin M, w r * (w r * ‖h r t‖ ^ 2)) ^ 2 ≤
   (∑ r : Fin M, w r ^ 2) * ∑ r : Fin M, (w r * ‖h r t‖ ^ 2) ^ 2 :=
   Gv Finset.univ w (fun r => w r * ‖h r t‖ ^ 2)
  have a : (∑ r : Fin M, w r ^ 2 * ‖h r t‖ ^ 2) = ∑ r, w r * (w r * ‖h r t‖ ^ 2) :=
   sC rfl fun _ _ => by ring
  have c : (∑ r : Fin M, (w r * ‖h r t‖ ^ 2) ^ 2) = ∑ r, w r ^ 2 * ‖h r t‖ ^ 4 :=
   sC rfl fun _ _ => by ring
  rw [a] at hk; rw [h7,c] at d; linarith
 refine (y7 ((F8 _ fun s _ => h8 s).const_mul _)
  ((F8 _ fun r _ => (h6 r).1.const_mul _).const_mul _) e).trans ?_
 rw [iK,iJ _ fun r _ => (h6 r).1.const_mul _]
 have b : (∑ r : Fin M, ∫ t, w r ^ 2 * ‖h r t‖ ^ 4 ∂uI) ≤ br M * (R ^ 4 * A) := by
  refine (sL fun r _ => ?_).trans_eq (by rw [← sN,h7])
  rw [iK]; exact gL (h6 r).2 (v7 _)
 exact (gL b (gN (by norm_num) (bs M))).trans_eq (by ring)
private lemma cx (K : Type*) [RK K] {M : ℕ} {R A : ℝ} {w : Fin M → ℝ}
 (h7 : ∑ r : Fin M, w r ^ 2 = br M)
 {h : Fin M → ℝ → K}
 (h6 : ∀ r, Ig (fun t => ‖h r t‖ ^ 2) uI ∧ ∫ t, ‖h r t‖ ^ 2 ∂uI ≤ R ^ 2 * A)
 (h8 : ∀ s : Fin M → Bool, Ig (fun t => ‖∑ r : Fin M, bD K (s r) * ((w r : K) * h r t)‖ ^ 2) uI) :
 bG (fun s : Fin M → Bool => ∫ t, ‖∑ r : Fin M, bD K (s r) * ((w r : K) * h r t)‖ ^ 2 ∂uI) ≤
  br M * R ^ 2 * A := by
 dsimp [bG]; rw [← iJ _ fun s _ => h8 s,← iK]; have a : ∀ t, ((2 : ℝ) ^ M)⁻¹ *
  (∑ s : Fin M → Bool, ‖∑ r : Fin M, bD K (s r) * ((w r : K) * h r t)‖ ^ 2) =
  ∑ r : Fin M, w r ^ 2 * ‖h r t‖ ^ 2 := fun t =>
  (bT K fun r => (w r : K) * h r t).trans (sC rfl fun r _ => by rw [y1,rO,mul_pow,sq_abs])
 simp_rw [a]; rw [iJ _ fun r _ => (h6 r).1.const_mul _]
 refine (sL (g := fun r => w r ^ 2 * (R ^ 2 * A)) fun r _ => ?_).trans_eq
  (by rw [← sN,h7]; ring)
 rw [iK]; exact gL (h6 r).2 (v7 _)
private lemma cy (K : Type*) [RK K] {M : ℕ} (hM : 1 ≤ M) {R A : ℝ} (hR : 0 ≤ R) (h8 : 0 < A)
 (h9 : A ≤ 1)
 (h : Fin M → ℝ → K) (hm : ∀ r, Mb (h r))
 (E : Fin M → Set ℝ) (hμE : ∀ r, uI (E r) ≤ ofReal A)
 (h6 : ∀ r t, t ∉ E r → h r t = 0) (h7 : ∀ r t, ‖h r t‖ ≤ R) :
 bG (fun s => (eN uI 2 1 (fun t => ∑ r : Fin M, ((((r.1 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) : ℝ) : K) *
   (bD K (s r) * h r t))).toReal) ≤
  R * sqrt A * (3 + sqrt (log (min 1 ((M : ℝ) * A) / A))) * sqrt (br M) := by
 set B : ℝ := min 1 ((M : ℝ) * A)
 have z : A ≤ B := le_min h9 (le_mul_of_one_le_left h8.le (by exact_mod_cast hM))
 set U : Set ℝ := ⋃ r : Fin M, E r; have x : uI U ≤ ofReal B := by
  dsimp [B]; rcases min_cases 1 ((M : ℝ) * A) with ⟨he,_⟩ | ⟨he,_⟩
  · rw [he,o1]
    exact (mM (sU U)).trans_eq
     (by rw [uI,unitIntervalMeasure,rV,vO,v1,o1])
  · rw [he,oM (cA M),oN]
    exact (q6 uI E).trans
     ((sL (g := fun _ => ofReal A) fun r _ => hμE r).trans_eq (by rw [sK,cF,nM]))
 let w : Fin M → ℝ := fun r => ((r.1 : ℝ) + 1) ^ (-(1 / 2 : ℝ))
 have n : ∀ r : Fin M, w r ^ 2 = ((r.1 : ℝ) + 1)⁻¹ := fun r => by
  have j : (0 : ℝ) < (r.1 : ℝ) + 1 := by positivity
  rw [← rC,← rM j.le,show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,Real.rpow_neg_one]
 have b : (∑ r : Fin M, w r ^ 2) = br M := (sC rfl fun r _ => n r).trans
   (Fin.sum_univ_eq_sum_range (fun r : ℕ => ((r : ℝ) + 1)⁻¹) M)
 let Z : (Fin M → Bool) → ℝ → K := fun s t => ∑ r : Fin M, bD K (s r) * ((w r : K) * h r t)
 have u : ∀ s t, (∑ r : Fin M, (w r : K) * (bD K (s r) * h r t)) = Z s t :=
  fun s t => sC rfl fun r _ => by ring
 have y : ∀ s, Mb (Z s) := fun s => sP Finset.univ fun r _ => (hm r).const_mul _ |>.const_mul _
 have D : ∀ r : Fin M, |w r| ≤ 1 := fun r => by
  have j : (1 : ℝ) ≤ (r.1 : ℝ) + 1 := le_add_of_nonneg_left (cA r.1); rw [aN (rP (z0.trans j) _)]
  exact rG j (by norm_num)
 have l : ∀ s t, ‖Z s t‖ ≤ (M : ℝ) * R := fun s t =>
  (nS _ _).trans ((sL (g := fun _ => R) fun r _ => by
   rw [y1,bE,u1,y1,rO]; exact (mul_le_mul (D r) (h7 r t) (nN _) z0).trans_eq
    (u1 R)).trans_eq (by rw [sK,cF,nM]))
 have a : ∀ (q : ℕ) (s : Fin M → Bool), Ig (fun t => ‖Z s t‖ ^ q) uI := fun q s =>
  Integrable.of_bound ((y s).norm.pow_const q).aestronglyMeasurable (((M : ℝ) * R) ^ q)
   (aA _ fun t => by rw [rN (pow_nonneg (nN _) _)]; exact A4 (nN _) (l s t) q)
 have f : ∀ s, (eN uI 2 1 (Z s)).toReal ≤ (3 : ℝ) ^ (3 / 4 : ℝ) * A ^ (1 / 4 : ℝ) *
   (∫ t, ‖Z s t‖ ^ 4 ∂uI) ^ (1 / 4 : ℝ) +
  sqrt (log (B / A)) * sqrt (∫ t, ‖Z s t‖ ^ 2 ∂uI) := fun s =>
  ct h8 z x (y s) (funext fun t => by
   by_cases ht : t ∈ U
   · exact iM ht (Z s)
   · rw [F7 ht (Z s)]
     exact (sZ fun r _ => by rw [h6 r t (fun h => ht (uM.mpr ⟨r,h⟩)),u3,u3]).symm)
   (a 2 s) (a 4 s)
 have e : ∀ (q : ℕ), 1 ≤ q → ∀ r : Fin M, Ig (fun t => ‖h r t‖ ^ q) uI ∧
   ∫ t, ‖h r t‖ ^ q ∂uI ≤ R ^ q * A :=
  fun q hq r => cv hR h8 (hm r) (hμE r) (h6 r) (h7 r) q hq
 have m : bG (fun s => ∫ t, ‖Z s t‖ ^ 4 ∂uI) ≤ 3 * br M ^ 2 * R ^ 4 * A := cw K
  (fun r => rP (C6 r.1).le _) b (e 4 (Nat.succ_pos 3)) (a 4)
 have p : bG (fun s => ∫ t, ‖Z s t‖ ^ 2 ∂uI) ≤ br M * R ^ 2 * A := cx K b (e 2 (Nat.succ_pos 1))
  (a 2)
 have d : ∀ s, 0 ≤ ∫ t, ‖Z s t‖ ^ 4 ∂uI := fun _ => y6 fun _ => pow_nonneg (nN _) 4
 have k : (3 : ℝ) ^ (3 / 4 : ℝ) * A ^ (1 / 4 : ℝ) * bG
  (fun s => (∫ t, ‖Z s t‖ ^ 4 ∂uI) ^ (1 / 4 : ℝ)) ≤
  3 * R * sqrt A * sqrt (br M) :=
  (gL ((bP d).trans (rL (bM d) m (by norm_num)))
   (gN (rP (by norm_num) _) (rP h8.le _))).trans_eq
   (cu hR h8 (bs M))
 have C : sqrt (br M * R ^ 2 * A) = sqrt (br M) * R * sqrt A := by
  rw [sqrt_mul (gN (bs M) (v7 R)),sqrt_mul (bs M),sqrt_sq hR]
 have i : sqrt (log (B / A)) * bG (fun s => sqrt (∫ t, ‖Z s t‖ ^ 2 ∂uI)) ≤
  R * sqrt A * sqrt (log (B / A)) * sqrt (br M) :=
  (gL ((bO fun _ => y6 fun _ => v7 _).trans (A1 p)) (A2 _)).trans_eq (by rw [C]; ring)
 have o : ∀ s, (eN uI 2 1 (fun t => ∑ r : Fin M, (w r : K) * (bD K (s r) * h r t))).toReal ≤ (3 : ℝ)
  ^ (3 / 4 : ℝ) * A ^ (1 / 4 : ℝ) * (∫ t, ‖Z s t‖ ^ 4 ∂uI) ^ (1 / 4 : ℝ) +
  sqrt (log (B / A)) * sqrt (∫ t, ‖Z s t‖ ^ 2 ∂uI) := fun s => by
  rw [show (fun t => ∑ r : Fin M,(w r : K) * (bD K (s r) * h r t)) = Z s from funext (u s)]
  exact f s
 refine (bL o).trans ?_
 rw [bJ]; have v : ∀ c (F : (Fin M → Bool) → ℝ), bG (fun s => c * F s) = c * bG F :=
  fun c F => by dsimp [bG]; rw [← sM,u6]
 rw [v,v]; exact (u9 k i).trans_eq (by ring)
private lemma cz (K : Type*) [RK K] {p : ℝ} (h9 : 1 < p) (ho : p ≤ 2) {M : ℕ} (hM : 1 ≤ M) {R A : ℝ}
 (hR : 0 ≤ R) (h8 : 0 ≤ A) (hh : A ≤ 1)
 (h : Fin M → ℝ → K) (hm : ∀ r, Mb (h r))
 (E : Fin M → Set ℝ) (hμE : ∀ r, uI (E r) ≤ ofReal A)
 (h6 : ∀ r t, t ∉ E r → h r t = 0) (h7 : ∀ r t, ‖h r t‖ ≤ R) :
 bG (fun s => (eN uI p 1 (fun t => ∑ r : Fin M, (ci p r : K) * (bD K (s r) * h r t))).toReal) ≤
  ck p * R * A ^ (1 / p) * cj p M := by
 by_cases d : p < 2
 · simp only [ci,ck,cj,x5 d,RCLike.ofReal_one,u1]
   refine (cp K h9 d hM hR h8 h hm E hμE h6 h7).trans ?_
   rcases C5 h8 with c | a
   · have n : p⁻¹ ≠ 0 := inv_ne_zero (z1.trans h9).ne'
     simp [← c,Real.zero_rpow n]
   have j : 0 < 1 / p - 1 / 2 := by
    rw [sub_pos,one_div_lt_one_div (by norm_num) (z1.trans h9)]; exact d
   have b : (0 : ℝ) < M := cP.mpr hM
   have hB : (min 1 ((M : ℝ) * A)) ^ (1 / p - 1 / 2) ≤ ((M : ℝ) * A) ^ (1 / p - 1 / 2) := rL
    (lt_min z1 (u7 b a)).le (x3 _ _) j.le
   calc sqrt (p / (2 - p)) * (min 1 ((M : ℝ) * A)) ^ (1 / p - 1 / 2) * sqrt (M : ℝ) * R * sqrt A
     ≤ sqrt (p / (2 - p)) * ((M : ℝ) * A) ^ (1 / p - 1 / 2) * sqrt (M : ℝ) * R * sqrt A := by gcongr
     _ = sqrt (p / (2 - p)) * R * A ^ (1 / p) * (M : ℝ) ^ (1 / p) := by
         rw [F9 b.le a.le,rQ (M : ℝ),rQ A]
         have h1 : (M : ℝ) ^ (1 / p - 1 / 2) * (M : ℝ) ^ (1 / 2 : ℝ) = (M : ℝ) ^ (1 / p) := by
          rw [← rA b]; congr 1; ring
         have h2 : A ^ (1 / p - 1 / 2) * A ^ (1 / 2 : ℝ) = A ^ (1 / p) := by
          rw [← rA a]; congr 1; ring
         calc _ = sqrt (p / (2 - p)) * R * (A ^ (1 / p - 1 / 2) * A ^ (1 / 2 : ℝ)) *
               ((M : ℝ) ^ (1 / p - 1 / 2) * (M : ℝ) ^ (1 / 2 : ℝ)) := by ring
           _ = _ := by rw [h1,h2]
 · have e : p = 2 := v8 ho (E4.mp d)
   subst e; simp only [ci,ck,cj,lt_irrefl,if_false]; rcases C5 h8 with c | a
   · have f : ∀ s : Fin M → Bool, eN uI 2 1
      (fun t => ∑ r : Fin M,
       ((((r.1 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) : ℝ) : K) * (bD K (s r) * h r t)) = 0 := by
      intro s; have hr : ∀ r : Fin M, ∀ᵐ t ∂uI, h r t = 0 := fun r => ae_iff.mpr
       (mA (fun t ht => by_contra fun hn => ht (h6 r t hn))
        (nonpos_iff_eq_zero.mp (by simpa [← c] using hμE r)))
      rw [ak (g := (0 : ℝ → K)) 2 1 ((ae_all_iff.mpr hr).mono fun t ht => by simp [ht]), am]
     simp_rw [f,Gb]; rw [bI]; exact gN (gN (gN (by norm_num) hR) (rP h8 _))
      (z0.trans (bt hM))
   refine (cy K hM hR a hh h hm E hμE h6 h7).trans ?_
   have k : 1 ≤ br M := bt hM; have m : log (min 1 ((M : ℝ) * A) / A) ≤ br M := by
    have l : min 1 ((M : ℝ) * A) / A ≤ (M : ℝ) + 1 := by
     calc min 1 ((M : ℝ) * A) / A ≤ (M : ℝ) * A / A := div_le_div_of_nonneg_right (x3 _ _) a.le
       _ = M := mul_div_cancel_right₀ _ a.ne'
       _ ≤ (M : ℝ) + 1 := by linarith
    exact (Real.log_le_log (v4 (lt_min z1 (by positivity)) a) l).trans
     (bu M)
   have o : sqrt (br M) ≤ br M := by
    have := gR (Real.one_le_sqrt.mpr k) (A2 (br M)); simpa [Real.mul_self_sqrt (bs M)] using this
   rw [← rQ]
   calc R * sqrt A * (3 + sqrt (log (min 1 ((M : ℝ) * A) / A))) * sqrt (br M)
     ≤ R * sqrt A * (3 * sqrt (br M) + sqrt (br M)) * sqrt (br M) :=
         gR (gL (u9 (by linarith [Real.one_le_sqrt.mpr k]) (A1 m))
          (by positivity)) (A2 _)
     _ = 4 * R * sqrt A * br M := by
         have i : (3 * sqrt (br M) + sqrt (br M)) * sqrt (br M) = 4 * br M := by
          rw [show 3 * sqrt (br M) + sqrt (br M) = 4 * sqrt (br M) by ring, u4,
           Real.mul_self_sqrt (bs M)]
         rw [u4 (R * sqrt A),i]; ring
private lemma cB (Q : Type*) [RK Q] {p : ℝ} (h7 : 1 < p) (h9 : p ≤ 2) (R A : ℝ) (hR : 0 ≤ R)
 (h6 : 0 < A) (h8 : A ≤ 1) :
 ∃ f : ℕ → ℝ, Tendsto (fun M => f M / cj p M) atTop (𝓝 0) ∧
  ∀ {M : ℕ} (_ : 1 ≤ M) (h : Fin M → ℝ → Q), (∀ r, Mb (h r)) →
   ∀ E : Fin M → Set ℝ, (∀ r, uI (E r) ≤ ofReal A) → (∀ r t, t ∉ E r → h r t = 0) →
    (∀ r t, ‖h r t‖ ≤ R) →
    bG (fun s => (eN uI p 1 (fun t => ∑ r : Fin M, (ci p r : Q) * (bD Q (s r) * h r t))).toReal) ≤
     f M := by
 by_cases b : p < 2
 · refine ⟨fun M => ck p * R * sqrt A * sqrt (M : ℝ),?_,?_⟩
   · have k : 0 < 1 / p - 1 / 2 := by
      rw [sub_pos,one_div_lt_one_div (by norm_num) (z1.trans h7)]; exact b
     have ht : Tendsto (fun M : ℕ =>
      ck p * R * sqrt A * (M : ℝ) ^ (-(1 / p - 1 / 2))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop k).comp tendsto_natCast_atTop_atTop).const_mul
       (ck p * R * sqrt A)
     refine ht.congr' (eventually_atTop.mpr ⟨1,fun M hM => ?_⟩)
     have l : (0 : ℝ) < M := cP.mpr hM; simp only [cj,x5 b,mul_div_assoc,rQ]
     congr 1; rw [← rpow_sub l]; congr 1; ring
   · intro M hM h hm E d a c
     simp only [ci,ck,x5 b,RCLike.ofReal_one,u1]
     refine (cp Q h7 b hM hR h6.le h hm E d a c).trans ?_
     have m : (min 1 ((M : ℝ) * A)) ^ (1 / p - 1 / 2) ≤ 1 :=
      rpow_le_one (lt_min z1 (by positivity)).le (x4 _ _)
       (I3.mpr ((one_div_lt_one_div (by norm_num) (z1.trans h7)).mpr b).le)
     calc sqrt (p / (2 - p)) * (min 1 ((M : ℝ) * A)) ^ (1 / p - 1 / 2) * sqrt (M : ℝ) * R * sqrt A
       ≤ sqrt (p / (2 - p)) * 1 * sqrt (M : ℝ) * R * sqrt A := by gcongr
       _ = _ := by ring
 · have i : p = 2 := v8 h9 (E4.mp b)
   subst i; set K := R * sqrt A * (3 + sqrt (log (1 / A))); refine ⟨fun M => K * sqrt (br M),?_,?_⟩
   · have e : Tendsto br atTop atTop := tendsto_atTop_mono bu
       (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
     have ht : Tendsto (fun M : ℕ => K * (sqrt (br M))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_mono' atTop (j8 fun _ => v9)
        (Real.tendsto_sqrt_atTop.comp e))).const_mul K
     refine ht.congr' (eventually_atTop.mpr ⟨1,fun M hM => ?_⟩)
     have g : 0 < br M := z1.trans_le (bt hM); simp only [cj,lt_irrefl,if_false,mul_div_assoc]
     congr 1; rw [eq_div_iff g.ne', inv_mul_eq_div, div_eq_iff (sqrt_pos.mpr g).ne',
      Real.mul_self_sqrt g.le]
   · intro M hM h hm E d a c
     simp only [ci,lt_irrefl,if_false]; refine (cy Q hM hR h6 h8 h hm E d a c).trans ?_
     have j : log (min 1 ((M : ℝ) * A) / A) ≤ log (1 / A) :=
      Real.log_le_log (v4 (lt_min z1 (by positivity)) h6)
       (div_le_div_of_nonneg_right (x4 _ _) h6.le)
     exact gR (gL (u8 (A1 j) 3) (by positivity)) (A2 _)
private lemma cC {x : ℕ → ℕ → R} (hx : ∀ i n, x i n ∈ Icc (0 : R) 1) :
 ∃ (f : ℕ → ℕ) (a : ℕ → R), StrictMono f ∧ (∀ i, a i ∈ Icc (0 : R) 1) ∧
  ∀ i, Tendsto (fun n => x i (f n)) atTop (𝓝 (a i)) := by
 have s : ∀ (i : ℕ) (g : ℕ → ℕ), StrictMono g →
  ∃ (ψ' : ℕ → ℕ) (L : R), StrictMono ψ' ∧ L ∈ Icc (0 : R) 1 ∧
   (∃ o : ℕ → ℕ, StrictMono o ∧ ψ' = g ∘ o) ∧
   Tendsto (fun n => x i (ψ' n)) atTop (𝓝 L) := by
  intro i g hψ; obtain ⟨L,hL,o,hτ,ht⟩ := isCompact_Icc.tendsto_subseq fun n => hx i (g n)
  exact ⟨g ∘ o, L, hψ.comp hτ, hL, ⟨o,hτ,rfl⟩, ht⟩
 choose nextSub limVal d l b c using s
 let chain : ∀ i : ℕ, {g : ℕ → ℕ // StrictMono g} := fun i => Nat.rec ⟨id,strictMono_id⟩
  (fun k q => ⟨nextSub k q.1 q.2,d k q.1 q.2⟩) i
 let a : ℕ → R := fun i => limVal i (chain i).1 (chain i).2
 have p : ∀ i j, i ≤ j → ∃ o : ℕ → ℕ, StrictMono o ∧ (chain j).1 = (chain i).1 ∘ o := by
  intro i j v; induction j, v using Nat.le_induction with
  | base => exact ⟨id,strictMono_id,rfl⟩
  | succ k w ih =>
   obtain ⟨τ1,u,h1⟩ := ih; obtain ⟨τ2,t,h2⟩ := b k (chain k).1 (chain k).2
   exact ⟨τ1 ∘ τ2, u.comp t, by change nextSub k (chain k).1 (chain k).2 = _; rw [h2,h1]; rfl⟩
 let f : ℕ → ℕ := fun n => (chain n).1 n
 have h : StrictMono f := strictMono_nat_of_lt_succ fun n => by
  obtain ⟨o,hτ,r⟩ := p n (n + 1) (Ge n); change (chain n).1 n < (chain (n + 1)).1 (n + 1)
  rw [r,E2]; exact (chain n).2 (Nat.lt_of_lt_of_le (Gu n) (hτ.id_le _))
 refine ⟨f,a,h,fun i => l i _ _,fun i => ?_⟩
 have m : Tendsto (fun n => x i ((chain (i + 1)).1 n)) atTop (𝓝 (a i)) := c i (chain i).1
  (chain i).2
 rw [tP] at m ⊢; intro e hε; obtain ⟨N,hN⟩ := m e hε; refine ⟨max N (i + 1),fun n hn => ?_⟩
 obtain ⟨o,hτ,r⟩ := p (i + 1) n (x1 N (i + 1) |>.trans hn); dsimp [f]; rw [r,E2]
 exact hN (o n) ((x2 N (i + 1)).trans (hn.trans (hτ.id_le _)))
private lemma cD {K E : Type*} [RK K] [NG E] [NS K E] {p : R} [Fact (1 ≤ p)] (S : be K p →L[K] E)
 {M : ℕ} {idx : Fin M → ℕ}
 (h6 : Function.Injective idx) (s : Fin M → Bool) :
 ‖S (∑ r : Fin M, bD K (s r) • bl K p (idx r))‖ ≤ ‖S‖ * p * (M : R) ^ (1 / p) := by
 classical
 let A : Finset ℕ := Finset.univ.image idx
 let sf : ℕ → K := fun k => if h : ∃ r : Fin M, idx r = k then bD K (s h.choose) else 1
 have b : (∑ r : Fin M, bD K (s r) • bl K p (idx r)) = ∑ k ∈ A, sf k • bl K p k := by
  rw [B6 fun _ _ _ _ h => h6 h]; refine sC rfl fun r _ => ?_
  have a : ∃ j : Fin M, idx j = idx r := ⟨r,rfl⟩; simp only [sf,x7 a,h6 a.choose_spec]
 have c : ‖∑ r : Fin M, bD K (s r) • bl K p (idx r)‖ = p * (M : R) ^ (1 / p) := by
  rw [b, bq K p A sf fun k _ => by dsimp [sf]; split_ifs <;> simp [bE], cJ _ h6, cU, j6]
 have h := S.le_opNorm (∑ r : Fin M, bD K (s r) • bl K p (idx r)); rwa [c,← u4] at h
private lemma cE {W : Type*} [MS W] {K : Type*} [RK K] (u : Measure W) {p : R} (h8 : 2 < p)
 [Fact (1 ≤ p)]
 (S : be K p →L[K] Lp (bf K p) 1 u)
 {c₀ : R} (hc₀ : 0 < c₀) (idx : ℕ → ℕ) (h7 : StrictMono idx)
 (h6 : ∀ n : ℕ, c₀ ≤ ‖S (bl K p (idx n))‖) : False := by
 have D : 1 < p := by linarith
 have z : 0 < p := by linarith
 have kg : Fact (1 ≤ p) := ⟨D.le⟩; obtain ⟨d,hδ,Z⟩ := ca u D S (c₀ / 2) (v6 hc₀)
 set k : R := d ^ (1 / p - 1); have c : 0 < k := rF hδ _
 set c₁ : R := c₀ / (2 * k); have J : 0 < c₁ := v4 hc₀ (u7 zero_lt_two c)
 let toL1 := bx K p; have o : ∀ n : ℕ, c₁ ≤ ∫ w, ‖toL1 ((S (bl K p (idx n)) : W → _) w)‖ ∂u := by
  intro n; set f := S (bl K p (idx n))
  have hI : ∀ w, ‖(f : W → _) w‖ ≤ (bY p d (((f : W → _) w).1 : R → K)).toReal +
    k * ‖toL1 ((f : W → _) w)‖ := by
   intro w; set g := (f : W → bf K p) w
   have k6 := b2 D.le hδ g.1.aemeasurable; have G : bY p d (g.1 : R → K) ≠ ⊤ :=
    ((bZ p d _).trans_lt g.2).ne
   have hO : (∫⁻ t, (‖(g.1 : R → K) t‖₊ : R8) ∂uI) ≠ ⊤ :=
    ((bw D.le g.1.aemeasurable).trans_lt g.2).ne
   have O : ofReal k * (∫⁻ t, (‖(g.1 : R → K) t‖₊ : R8) ∂uI) ≠ ⊤ := eM ENNReal.ofReal_ne_top hO
   have h9 := tM (j2.mpr ⟨G,O⟩) k6; rw [← LS.nd,tA G O,tU,tO c.le] at h9
   have k8 : ‖toL1 g‖ = (∫⁻ t, (‖(g.1 : R → K) t‖₊ : R8) ∂uI).toReal := by
    have k5 : MemLp (g.1 : R → K) 1 uI := ⟨g.1.aestronglyMeasurable, F3.trans_lt
      (lX (by simpa [enorm_eq_nnnorm] using bw (Fact.out : 1 ≤ p) g.1.aemeasurable) g.2)⟩
    have k3 : (bx K p g : R → K) =ᵐ[uI] (g.1 : R → K) := k5.coeFn_toLp
    rw [lD, F3, lH (k3.mono fun _ h => by rw [h])]
    simp_rw [F4]
   rwa [← k8] at h9
  have B : Ig (fun w => (bY p d (((f : W → _) w).1 : R → K)).toReal) u := by
   have hh : Continuous (fun g : bf K p => (bY p d (g.1 : R → K)).toReal) :=
    Metric.continuous_iff.mpr fun g1 e hε => ⟨e, hε, fun g2 h => by
     rw [j0]; exact (b5 D hδ g2 g1).trans_lt (by rwa [y5] at h)⟩
   exact ((mY.mp (lP f)).norm).mono'
    (hh.comp_aestronglyMeasurable (lA f))
    (aA _ fun w => by rw [rN tN,LS.nd]; exact tM ((f : W → _) w).2.ne (bZ p d _))
  have q : Ig (fun w => ‖toL1 ((f : W → _) w)‖) u := (toL1.integrable_comp (mY.mp <| lP f)).norm
  have b := y7 ((mY.mp (lP f)).norm) (B.add (q.const_mul k)) hI
  have ho := integral_add B (q.const_mul k); dsimp [Pi.add_apply] at b
  rw [ho,iK] at b; have ki : ‖f‖ = ∫ w, ‖(f : W → _) w‖ ∂u := by rw [lD,F3,y9 (lA f)]
  have h1 := h6 n; have h2 := Z (idx n)
  have i : c₀ / 2 ≤ k * ∫ w, ‖toL1 ((f : W → _) w)‖ ∂u := by linarith
  rw [show c₁ = (c₀ / 2) / k by simp [c₁]; ring, div_le_iff₀' c]
  exact i
 have hD : Tendsto (fun M : ℕ => ((‖S‖ + 1) * p) * (M : R) ^ (-(1 / 2 - 1 / p))) atTop (𝓝 0) := by
  have k2 : 0 < 1 / 2 - 1 / p := by rw [sub_pos,one_div_lt_one_div z zero_lt_two]; exact h8
  simpa using ((tendsto_rpow_neg_atTop k2).comp tendsto_natCast_atTop_atTop).const_mul
   ((‖S‖ + 1) * p)
 obtain ⟨M0,k7⟩ := (tP.mp hD)
  (c₁ / (2 * sqrt 3)) (by positivity)
 set M : ℕ := max M0 4; have U : 4 ≤ M := x1 M0 4; have y : 0 < M := by omega
 have N : (0 : R) < M := cP.mpr y; have k9 : (‖S‖ + 1) * p * (M : R) ^ (1 / p) <
  c₁ / (2 * sqrt 3) * sqrt (M : R) := by
  have h1 := k7 M (x2 M0 4); rw [j0,v1,aN (by positivity)] at h1
  have h2 := E3 h1 (sqrt_pos.mpr N)
  have h3 : (M : R) ^ (-(1 / 2 - 1 / p)) * sqrt (M : R) = (M : R) ^ (1 / p) := by
   rw [rQ,← rA N]; congr 1; ring
  simpa only [u4,h3] using h2
 let uLp : Fin M → Lp (Lp K 1 uI) 1 u := fun r => (mY.mpr
   (toL1.integrable_comp (mY.mp <| lP (S (bl K p (idx r.1)))))).toLp _
 have P : ∀ r : Fin M, ∃ (sf : SF W (Lp K 1 uI)) (a : Ig sf u),
   ‖uLp r - (mY.mpr a).toLp sf‖ < c₁ / (4 * (M : R)) := by
  intro r; obtain ⟨g,kb,kh⟩ := Metric.mem_closure_iff.mp
   (Lp.simpleFunc.dense q9 (uLp r)) (c₁ / (4 * (M : R))) (by positivity)
  let gs : Lp.simpleFunc (Lp K 1 uI) 1 u := ⟨g,kb⟩; let sf := Lp.simpleFunc.toSimpleFunc gs
  have x : (sf : W → Lp K 1 uI) =ᵐ[u] g := D9 gs
  have a : Ig sf u := mY.mp ((lP g).ae_eq x.symm); have k4 : g = (mY.mpr a).toLp sf := by
   rw [lE]; exact x.symm.trans (mY.mpr a).coeFn_toLp.symm
  exact ⟨sf,a,by rwa [← k4,← y5]⟩
 obtain ⟨sf,a,A⟩ : ∃ (sf : Fin M → SF W (Lp K 1 uI))
  (a : ∀ r, Ig (sf r) u), ∀ r, ‖uLp r - (mY.mpr (a r)).toLp (sf r)‖ < c₁ / (4 * (M : R)) := by
  choose sf a A using P; exact ⟨sf,a,A⟩
 have C : ∀ r : Fin M, 3 * c₁ / 4 ≤ ∫ w, ‖sf r w‖ ∂u := fun r => by
  have hu : c₁ ≤ ‖uLp r‖ := by
   refine (o r.1).trans_eq ?_
   rw [lT,F3,y9 (toL1.integrable_comp (mY.mp <| lP _)).aestronglyMeasurable]
  have kd : ‖uLp r‖ ≤ ‖(mY.mpr (a r)).toLp (sf r)‖ + ‖uLp r - (mY.mpr (a r)).toLp (sf r)‖ := by
   simpa using norm_le_insert' (uLp r) ((mY.mpr (a r)).toLp (sf r))
  have k1 : ‖(mY.mpr (a r)).toLp (sf r)‖ = ∫ w, ‖sf r w‖ ∂u := by
   rw [lT,F3,y9 (a r).aestronglyMeasurable]
  have kf : c₁ / (4 * (M : R)) ≤ c₁ / 4 := div_le_div_of_nonneg_left J.le (by positivity)
    (by linarith [show (1 : R) ≤ M by exact_mod_cast y])
  linarith [A r]
 have T : ∀ w : W, (sqrt 3)⁻¹ * sqrt (∑ r : Fin M, ‖sf r w‖ ^ 2) ≤
  bG (fun s => ‖∑ r : Fin M, bD K (s r) • sf r w‖) := by
  intro w; have m : ∀ s : Fin M → Bool, ‖∑ r : Fin M, bD K (s r) • sf r w‖ =
    ∫ t, ‖∑ r : Fin M, bD K (s r) * ((sf r w : R → K) t)‖ ∂uI := by
   intro s; have H : ((∑ r : Fin M, bD K (s r) • sf r w : Lp K 1 uI) : R → K) =ᵐ[uI]
    fun t => ∑ r : Fin M, bD K (s r) * ((sf r w : R → K) t) := by
    have l : ∀ F : Finset (Fin M), ((∑ r ∈ F, bD K (s r) • sf r w : Lp K 1 uI) : R → K) =ᵐ[_]
      fun t => ∑ r ∈ F, bD K (s r) * ((sf r w : R → K) t) := fun F => by
     classical
     induction F using Finset.induction_on with
     | empty =>
      simp_rw [sY]; exact lZ K 1 uI
     | @insert j F hj ih =>
      rw [sI hj]; filter_upwards [lB (bD K (s j) • sf j w) (∑ r ∈ F, bD K (s r) • sf r w),
       lS (bD K (s j)) (sf j w), ih] with t h1 h2 h3
      rw [h1,pA,h2,pS,qM,h3,sI hj]
    exact l Finset.univ
   rw [lD, F3, y9 (B5 Finset.univ fun r _ => (lA (sf r w)).const_mul _),
    lH (H.mono fun t ht => by rw [ht])]
  simp_rw [m]; rw [bG, ← iJ _ fun s _ => (F8 _ fun r _ => (mY.mp <| lP (sf r w)).const_mul _).norm,
   ← iK]
  have Q := bX uI (fun r t => ‖(sf r w : R → K) t‖) (fun _ _ => nN _)
   (fun r => (mY.mp <| lP (sf r w)).norm)
  have E : ∀ r : Fin M, (∫ t, ‖(sf r w : R → K) t‖ ∂uI) = ‖sf r w‖ := fun r => by
    rw [lD,F3,y9 (lA (sf r w))]
  simp_rw [E] at Q
  calc (sqrt 3)⁻¹ * sqrt (∑ r, ‖sf r w‖ ^ 2)
    ≤ (sqrt 3)⁻¹ * ∫ t, sqrt (∑ r, ‖(sf r w : R → K) t‖ ^ 2) ∂uI := gL Q (by positivity)
    _ = ∫ t, (sqrt 3)⁻¹ * sqrt (∑ r, ‖(sf r w : R → K) t‖ ^ 2)
        ∂uI := (iK _ _).symm
    _ ≤ _ := y7
        (by
         have V : AM (fun t => ∑ r : Fin M, ‖(sf r w : R → K) t‖ ^ 2) uI := B5 Finset.univ
          fun r _ => ((lA (sf r w)).norm.pow 2)
         refine ((F8 Finset.univ fun r _ => (mY.mp <| lP (sf r w)).norm).mono'
          (Real.continuous_sqrt.comp_aestronglyMeasurable V)
          (aA _ fun t => ?_)).const_mul _
         rw [rN (A2 _)]; exact sqrt_le_iff.mpr ⟨sG fun j _ => nN ((sf j w : R → K) t), by
          rw [sq,sN]; exact sL fun r hr => by
           rw [sq]; exact gL
            (sO (f := fun j => ‖(sf j w : R → K) t‖) (fun _ _ => nN _) hr) (nN _)⟩)
        ((F8 _ fun s _ => (F8 _ fun r _ => (mY.mp <| lP (sf r w)).const_mul
          (bD K (s r))).norm).const_mul _)
        (fun t => bV K fun r => (sf r w : R → K) t)
 have Y : (sqrt 3)⁻¹ * (3 * c₁ / 4) * sqrt (M : R) ≤
  bG (fun s => ∫ w, ‖∑ r : Fin M, bD K (s r) • sf r w‖ ∂u) := by
  have k0 : Ig (fun w => sqrt (∑ r : Fin M, ‖sf r w‖ ^ 2)) u := (F8 _ fun r _ => (a r).norm).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable
     (B5 _ fun r _ => (a r).norm.aestronglyMeasurable.pow 2))
    (aA _ fun w => by
     rw [rN (A2 _)]; exact sqrt_le_iff.mpr ⟨sG fun _ _ => nN _, by
      rw [sq,sN]; exact sL fun r hr => by
       rw [sq]; exact gL
        (sO (f := fun j => ‖sf j w‖) (fun _ _ => nN _) hr) (nN _)⟩)
  have b := y7 (k0.const_mul _) ((F8 _ fun s _ =>
    (F8 _ fun r _ => (a r).smul (bD K (s r))).norm).const_mul _) T
  rw [iK,iK,iJ _ fun s _ => (F8 _ fun r _ => (a r).smul (bD K (s r))).norm] at b
  refine le_trans ?_ b
  rw [u4]; refine gL
   (le_trans ?_ (bX u (fun r w => ‖sf r w‖)
    (fun _ _ => nN _) (fun r => (a r).norm))) (by positivity)
  rw [← sqrt_sq (show 0 ≤ 3 * c₁ / 4 by positivity),← sqrt_mul (by positivity)]
  refine A1 ?_
  calc (3 * c₁ / 4) ^ 2 * (M : R) = ∑ _ : Fin M, (3 * c₁ / 4) ^ 2 := by simp [mul_comm]
    _ ≤ ∑ r : Fin M, (∫ w, ‖sf r w‖ ∂u) ^ 2 := sL fun r _ => A4 (by positivity) (C r) 2
 have X : bG (fun s => ∫ w, ‖∑ r : Fin M, bD K (s r) • sf r w‖ ∂u) ≤
  ‖S‖ * p * (M : R) ^ (1 / p) + c₁ / 4 := by
  refine (bL fun s => ?_).trans_eq (bI _ _)
  have h1 : (∫ w, ‖∑ r : Fin M, bD K (s r) • sf r w‖ ∂u) ≤ ‖∑ r : Fin M, bD K (s r) • uLp r‖ +
    ∑ r : Fin M, ‖uLp r - (mY.mpr (a r)).toLp (sf r)‖ := by
   have k1 : (∫ w, ‖∑ r : Fin M, bD K (s r) • sf r w‖ ∂u) = ‖∑ r : Fin M, bD K (s r) •
     (mY.mpr (a r)).toLp (sf r)‖ := by
    have H : ((∑ r : Fin M, bD K (s r) • (mY.mpr (a r)).toLp (sf r) : Lp _ 1 u) : W → _) =ᵐ[u]
     fun w => ∑ r : Fin M, bD K (s r) • sf r w := by
     have l : ∀ F : Finset (Fin M), ((∑ r ∈ F, bD K (s r) • (mY.mpr (a r)).toLp (sf r) : Lp _ 1 u) :
       W → _) =ᵐ[u]
       fun w => ∑ r ∈ F, bD K (s r) • sf r w := fun F => by
      classical
      induction F using Finset.induction_on with
      | empty => simp_rw [sY]; exact lZ _ 1 u
      | @insert j F hj ih =>
       rw [sI hj]; filter_upwards [lB (bD K (s j) • (mY.mpr (a j)).toLp (sf j))
        (∑ r ∈ F, bD K (s r) • (mY.mpr (a r)).toLp (sf r)),
        lS (bD K (s j)) ((mY.mpr (a j)).toLp (sf j)),
        (mY.mpr (a j)).coeFn_toLp, ih] with w a₁ a₂ a₃ a₄
       rw [a₁,pA,a₂,pS,a₃,a₄,sI hj]
     exact l Finset.univ
    have kc : Ig (fun w => ∑ r : Fin M, bD K (s r) • sf r w) u := F8 _
     fun r _ => (a r).smul (bD K (s r))
    rw [lD, F3, lH (H.mono fun w hω => by rw [hω]), ← ofReal_integral_norm_eq_lintegral_enorm kc,
     tO (y6 fun _ => nN _)]
   rw [k1]; have hG : (∑ r : Fin M, bD K (s r) • (mY.mpr (a r)).toLp (sf r)) =
    (∑ r : Fin M, bD K (s r) • uLp r) - ∑ r : Fin M, bD K (s r) •
      (uLp r - (mY.mpr (a r)).toLp (sf r)) := by
    simp [smul_sub,Finset.sum_sub_distrib]
   rw [hG]; refine (norm_sub_le _ _).trans (u8 ((nS _ _).trans (sL fun r _ => ?_)) _)
   rw [y3 (bD K (s r)) (uLp r - (mY.mpr (a r)).toLp (sf r)),bE,u1]
  have h2 : ‖∑ r : Fin M, bD K (s r) • uLp r‖ ≤
   ‖S (∑ r : Fin M, bD K (s r) • bl K p (idx r.1))‖ := by
   set v := S (∑ r : Fin M, bD K (s r) • bl K p (idx r.1))
   have H : ((∑ r : Fin M, bD K (s r) • uLp r : Lp _ 1 u) : W → _) =ᵐ[u]
    fun w => toL1 ((v : W → _) w) := by
    have l : ∀ F : Finset (Fin M), ((∑ r ∈ F, bD K (s r) • uLp r : Lp _ 1 u) : W → _) =ᵐ[u]
      fun w => toL1 (((∑ r ∈ F, bD K (s r) •
       S (bl K p (idx r.1)) : Lp _ 1 u) : W → _) w) := fun F => by
     classical
     induction F using Finset.induction_on with
     | empty =>
      simp_rw [sY]; filter_upwards [lZ (Lp K 1 uI) 1 u, lZ (bf K p) 1 u] with w a₁ a₂
      rw [a₁,a₂,Pi.zero_apply,Pi.zero_apply,map_zero]
     | @insert j F hj ih =>
      simp_rw [sI hj]; filter_upwards [lB (bD K (s j) • uLp j) (∑ r ∈ F, bD K (s r) • uLp r),
       lS (bD K (s j)) (uLp j),
       (mY.mpr (toL1.integrable_comp (mY.mp <| lP (S (bl K p (idx j.1)))))).coeFn_toLp,
       lB (bD K (s j) • S (bl K p (idx j.1))) (∑ r ∈ F, bD K (s r) • S (bl K p (idx r.1))),
       lS (bD K (s j)) (S (bl K p (idx j.1))), ih]
       with w a₁ a₂ a₃ b₁ b₂ hF
      rw [a₁,pA,a₂,pS,a₃,hF,b₁,pA,map_add,b₂,pS,map_smul]
    have hv : v = ∑ r : Fin M, bD K (s r) • S (bl K p (idx r.1)) := by simp [v,map_sum,map_smul]
    simpa [hv] using l Finset.univ
   rw [lD,lD,F3,F3]; refine tM (by simpa [eLpNorm_one_eq_lintegral_enorm] using
                 (lP v).2.ne) (lintegral_mono_ae (H.mono fun w hω => ?_))
   rw [hω,← ofReal_norm,← ofReal_norm]; exact oL ((toL1.le_opNorm _).trans
    ((gR (bz K p) (nN _)).trans_eq (u1 _)))
  have h3 : ‖S (∑ r : Fin M, bD K (s r) • bl K p (idx r.1))‖ ≤ ‖S‖ * p * (M : R) ^ (1 / p) :=
   cD S (fun r1 r2 h => Fin.ext (h7.injective h)) s
  have h4 : (∑ r : Fin M, ‖uLp r - (mY.mpr (a r)).toLp (sf r)‖) ≤ c₁ / 4 := by
   calc _ ≤ ∑ _ : Fin M, c₁ / (4 * (M : R)) := sL fun r _ => (A r).le
     _ = c₁ / 4 := by
         simp only [sK,cU,j6,nM]; have : (M : R) ≠ 0 := N.ne'; field_simp
  linarith
 have hY : c₁ / 4 ≤ (sqrt 3)⁻¹ * (c₁ / 4) * sqrt (M : R) := by
  have ka : sqrt 3 ≤ sqrt (M : R) := A1 (by linarith [show (4 : R) ≤ M by exact_mod_cast U])
  have h1 : (1 : R) ≤ (sqrt 3)⁻¹ * sqrt (M : R) :=
   (one_le_inv_mul₀ (sqrt_pos.mpr (by norm_num))).mpr ka
  have h2 := gR h1 (show 0 ≤ c₁ / 4 by positivity)
  linarith
 have ke : ‖S‖ * p * (M : R) ^ (1 / p) ≤ (‖S‖ + 1) * p * (M : R) ^ (1 / p) :=
  gR (gR (by linarith) z.le) (by positivity)
 have hW : (sqrt 3)⁻¹ * (3 * c₁ / 4) * sqrt (M : R) = c₁ / (2 * sqrt 3) * sqrt (M : R) +
   (sqrt 3)⁻¹ * (c₁ / 4) * sqrt (M : R) := by field_simp; ring
 linarith
private lemma cG {K : Type*} [RK K] {p : R} [Fact (1 ≤ p)] (F : Type*) [NG F] [NS K F] [FD K F]
 (Tm : be K p →L[K] PT K (bf K p) F) :
 ∃ (d : ℕ) (S : Fin d → (be K p →L[K] bf K p)) (b : Fin d → F),
  ∀ x, Tm x = ∑ i : Fin d, PT.tm (S i x) (b i) := by
 set d := Module.finrank K F; set b : Module.Basis (Fin d) K F := Module.finBasis K F
 let coord : Fin d → (F →L[K] K) := fun i => (b.coord i).toContinuousLinearMap
 let sl : Fin d → (PT K (bf K p) F →L[K] bf K p) := fun i => PT.lf <| LinearMap.mkContinuous₂
   (LinearMap.mk₂ K (fun g w => coord i w • g)
    (fun _ _ _ => by simp [smul_add]) (fun c g w => smul_comm (coord i w) c g)
    (fun _ _ _ => by simp [add_smul]) (fun _ _ _ => by simp [mul_smul]))
   ‖coord i‖ (fun g w => by
    dsimp; rw [y3,u5 ‖coord i w‖,u4]
    exact (gL ((coord i).le_opNorm w) (nN g)).trans_eq
     (by ring))
 have a : (∑ i : Fin d, ((PT.tm (𝕜 := K)).flip (b i)).comp (sl i)) =
  ContinuousLinearMap.id K _ := PT.et fun g w => by
  simp only [sum_apply,C0,Gw,sl,PT.lt,D2]
  change (∑ i : Fin d, PT.tm (b.coord i w • g) (b i)) = PT.tm g w; conv_rhs => rw [← b.sum_repr w]
  rw [E1]; exact sC rfl fun i _ => by simp [Module.Basis.coord_apply,map_smul]
 refine ⟨d,fun i => (sl i).comp Tm,fun i => b i,fun x => ?_⟩
 simpa [sum_apply] using (congrFun (x8 DFunLike.coe a) (Tm x)).symm
private lemma cH {K J : Type*} [RK K] {p : R} (h8 : 1 ≤ p) (S : Finset J) (f : J → R → K)
 (h7 : ∀ i ∈ S, Mb (f i))
 (h6 : ∀ i ∈ S, eN uI p 1 (f i) ≠ ⊤) :
 (eN uI p 1 (fun t => ∑ i ∈ S, f i t)).toReal ≤ ∑ i ∈ S, (eN uI p 1 (f i)).toReal := by
 classical
 have c : eN uI p 1 (fun t => ∑ i ∈ S, f i t) ≤ ∑ i ∈ S, eN uI p 1 (f i) := by
  induction S using Finset.induction_on with
  | empty => simp_rw [sY]; exact (am uI p).le
  | @insert a S ha ih =>
   simp_rw [sI ha,Finset.mem_insert] at h7 h6 ⊢; exact (az uI h8 (h7 a (Or.inl rfl)).aemeasurable
    (sP S fun i hi => h7 i (Or.inr hi)).aemeasurable).trans
    (u9 v9 (ih (fun i hi => h7 i (Or.inr hi)) (fun i hi => h6 i (Or.inr hi))))
 have b : (∑ i ∈ S, eN uI p 1 (f i)) ≠ ⊤ := (G6.mpr fun i hi => (h6 i hi).lt_top).ne
 exact (tM b c).trans_eq (Gl fun i hi => h6 i hi)
private lemma cI {Q : Type*} [RK Q] {p : R} (h7 : 1 < p) (_hp2 : p ≤ 2) {M : ℕ} (hM : 1 ≤ M) (J : ℕ)
 (g : Fin M → R → Q) (h6 : ∀ r, Mb (g r))
 (h8 : ∀ r t, ‖g r t‖ ≤ (2 : R) ^ (J : ℤ)) :
 bG (fun o => (eN uI p 1 (fun t => ∑ r : Fin M, (ci p r : Q) * (bD Q (o r) * g r t))).toReal) ≤
  (M : R) * p * (2 : R) ^ (-(J : ℤ)) + ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), bG
    (fun o => (eN uI p 1 (fun t => ∑ r : Fin M, (ci p r : Q) *
      (bD Q (o r) * (cd j (g r)).indicator (g r) t))).toReal) := by
 have d : 0 < p := z1.trans h7; have b : ∀ (f : R → Q) (B : R), 0 ≤ B → (∀ t, ‖f t‖ ≤ B) →
  eN uI p 1 f ≤ ofReal (p * B) := fun f B hB hf => by
  refine (al p (g := (univ : Set R).indicator fun _ => (B : Q))
   (aA _ fun t => by simp [abs_of_nonneg hB,hf t])).trans_eq ?_
  rw [as uI d univ (B : Q),uI,unitIntervalMeasure,rV,vO,
  v1,o1,ENNReal.one_rpow,u2,← oC,x0,rO,aN hB,oM d.le]
 have k : ∀ o : Fin M → Bool, (eN uI p 1
   (fun t => ∑ r : Fin M, (ci p r : Q) * (bD Q (o r) * g r t))).toReal ≤
  (M : R) * p * (2 : R) ^ (-(J : ℤ)) + ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
    (eN uI p 1 (fun t => ∑ r : Fin M, (ci p r : Q) *
     (bD Q (o r) * (cd j (g r)).indicator (g r) t))).toReal := by
  intro o; let sm : R → Q := fun t => ∑ r : Fin M, (ci p r : Q) *
   (bD Q (o r) * {x : R | ‖g r x‖ ≤ (2 : R) ^ (-(J : ℤ))}.indicator (g r) t)
  let dj : ℤ → R → Q := fun j t => ∑ r : Fin M, (ci p r : Q) *
   (bD Q (o r) * (cd j (g r)).indicator (g r) t)
  have y : (fun t => ∑ r : Fin M, (ci p r : Q) * (bD Q (o r) * g r t)) =
   fun t => sm t + ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), dj j t := by
   ext t
   conv_lhs => arg 2; ext r; rw [ch J (g r) (h8 r t)]
   simp only [mul_add,sA,sM,sm,dj]; rw [B8]
  have n : Mb sm := sP _ fun r _ =>
   (((h6 r).indicator (measurableSet_le (h6 r).norm mK)).const_mul _).const_mul _
  have e : ∀ j, Mb (dj j) := fun j => sP _ fun r _ => (((h6 r).indicator ((mV mK (h6 r).norm).inter
    (measurableSet_le (h6 r).norm mK))).const_mul _).const_mul _
  have m : eN uI p 1 sm ≤ ofReal ((M : R) * p * (2 : R) ^ (-(J : ℤ))) := by
   refine (b sm ((M : R) * (2 : R) ^ (-(J : ℤ))) (by positivity) fun t => ?_).trans_eq
    (x8 ofReal (by ring))
   refine (nS _ _).trans ((sL (g := fun _ => (2 : R) ^ (-(J : ℤ)))
    fun r _ => ?_).trans_eq (by simp [Finset.sum_const,nsmul_eq_mul]))
   have hw := cl p r; rw [y1,y1,rO,aP hw.1,bE,u1]; refine (gR hw.2 (nN _)).trans ?_
   rw [u1]; by_cases h : ‖g r t‖ ≤ (2 : R) ^ (-(J : ℤ))
   · rwa [iM (s := {x | ‖g r x‖ ≤ (2 : R) ^ (-(J : ℤ))}) h (g r)]
   · rw [F7 (s := {x | ‖g r x‖ ≤ (2 : R) ^ (-(J : ℤ))}) h (g r),y2]
     positivity
  have i : ∀ j, eN uI p 1 (dj j) ≠ ⊤ := fun j => nT oF
    (b (dj j) ((M : R) * (2 : R) ^ (j + 1)) (by positivity) fun t =>
     (nS _ _).trans ((sL (g := fun _ => (2 : R) ^ (j + 1)) fun r _ => by
      have hw := cl p r; rw [y1,y1,rO,aP hw.1,bE,u1]; refine (gR hw.2 (nN _)).trans ?_
      rw [u1]; by_cases h : t ∈ cd j (g r)
      · rw [iM h (g r)]; exact h.2
      · rw [F7 h (g r),y2]; positivity).trans_eq
        (by simp [Finset.sum_const,nsmul_eq_mul])))
  have q := az uI h7.le n.aemeasurable
   (sP (Finset.Ico (-(J : ℤ)) (J : ℤ)) fun j _ => e j).aemeasurable
  have c : eN uI p 1 (fun t => ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), dj j t) ≠ ⊤ := by
   have l : (∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), eN uI p 1 (dj j)) < ⊤ := G6.mpr
    fun j _ => (i j).lt_top
   refine nT l.ne ?_
   classical
   induction (Finset.Ico (-(J : ℤ)) (J : ℤ)) using Finset.induction_on with
   | empty =>
    simp_rw [sY]; exact (am (K := Q) uI p).le
   | @insert a S ha ih =>
    simp_rw [sI ha]; exact (az uI h7.le (e a).aemeasurable (sP S fun j _ => e j).aemeasurable).trans
     (u9 v9 ih)
  rw [y]; have u := tM (j2.mpr ⟨oF,c⟩)
   (q.trans (u9 m v9))
  have v : 0 ≤ (M : R) * p * (2 : R) ^ (-(J : ℤ)) := gN (gN (cA M) d.le) (A5 (C8 R) _).le
  rw [tA oF c,tO v] at u; have w : (eN uI p 1
   (fun t => ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), dj j t)).toReal ≤
   ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), (eN uI p 1 (dj j)).toReal :=
   cH h7.le (Finset.Ico (-(J : ℤ)) (J : ℤ)) dj (fun j _ => e j) (fun j _ => i j)
  exact u.trans (u8 w _)
 refine (bL k).trans_eq ?_
 rw [bJ,bI,bK]
private lemma cK {Q : Type*} [RK Q] {p : R} (h9 : 1 < p) (hD : p ≤ 2) [Fact (1 ≤ p)]
 (Su : be Q p →L[Q] bf Q p)
 {M J0 J₁ : ℕ} (hM : 1 ≤ M) (hW : J0 ≤ J₁)
 {e W δu ηH : R} (hε_pos : 0 < e) (hG : 0 < W) (hηH_pos : 0 < ηH)
 (hδu : ∀ k, (bY p δu ((Su (bl Q p k)).1 : R → Q)).toReal < e / ((M : R) * W))
 (h8 : (‖Su‖ * (2 : R) ^ (-(J₁ : ℤ))) ^ p ≤ δu)
 (ho : (M : R) * p * (2 : R) ^ (-(J₁ : ℤ)) < e / W)
 (hηH_le : ck p * ηH ^ (1 / p) * (1 + ∑ j ∈ Finset.Ico (-(J₁ : ℤ)) (J₁ : ℤ), (2 : R) ^ (j + 1)) ≤ e
  / W)
 (aHu : ℤ → R) (hI : ∀ j, aHu j ∈ Icc (0 : R) 1)
 (hO : (∑ j ∈ Finset.Ico (-(J₁ : ℤ)) (-(J0 : ℤ)) ∪ Finset.Ico (J0 : ℤ) (J₁ : ℤ), (2 : R) ^ j *
  (aHu j) ^ (1 / p)) < e / W)
 (ψMu : ℤ → ℕ → R) (hψMu_nn : ∀ j, 0 ≤ ψMu j M)
 (hψMu_bd : ∀ j ∈ Finset.Ico (-(J0 : ℤ)) (J0 : ℤ), 0 < aHu j →
  ∀ (h : Fin M → R → Q), (∀ r, Mb (h r)) →
  ∀ (E : Fin M → Set R),
  (∀ r, uI (E r) ≤ ofReal (min 1 (2 * aHu j))) →
  (∀ r t, t ∉ E r → h r t = 0) → (∀ r t, ‖h r t‖ ≤ (2 : R) ^ (j + 1)) →
  bG (fun s => (eN uI p 1 (fun t => ∑ r : Fin M, (ci p r : Q) * (bD Q (s r) * h r t))).toReal) ≤
   ψMu j M)
 (idx : Fin M → ℕ)
 (gr : Fin M → R → Q) (h6 : ∀ r, Mb (gr r))
 (h7 : ∀ r, ((Su (bl Q p (idx r))).1 : R → Q) =ᵐ[uI] gr r)
 (hh : ∀ r, ∀ j ∈ Finset.Ico (-(J₁ : ℤ)) (J₁ : ℤ), ce j (gr r) ≤
  if 0 < aHu j then min 1 (2 * aHu j) else ηH) :
 bG (fun s => ‖Su (∑ r : Fin M, ((ci p r : Q) * bD Q (s r)) • bl Q p (idx r))‖) ≤
  (∑ j ∈ Finset.Ico (-(J0 : ℤ)) (J0 : ℤ), ψMu j M) + ((4 * ck p + 3) * (e / W)) * cj p M := by
 have i : 0 < p := z1.trans h9; have U : 0 < M := Nat.lt_of_lt_of_le z1 hM
 have k9 : (0 : R) < M := cP.mpr U; set Kp : R := ck p
 have u : 0 < Kp := cn h9; have c : 1 ≤ cj p M := cm h9.le hM; have F : (2 : R) ^ (1 / p) ≤ 2 := by
  simpa using rE (by norm_num : (1 : R) ≤ 2)
   ((v5 i).mpr h9.le)
 let x : (Fin M → Bool) → be Q p := fun s => ∑ r : Fin M, ((ci p r : Q) * bD Q (s r)) • bl Q p
  (idx r)
 let Elg : Fin M → Set R := fun r => {t : R | (2 : R) ^ (J₁ : ℤ) < ‖gr r t‖}
 let gtr : Fin M → R → Q := fun r => (Elg r)ᶜ.indicator (gr r); have l : ∀ r, Mb (gtr r) := fun r =>
  (h6 r).indicator (mV mK (h6 r).norm).compl
 have z : ∀ s : Fin M → Bool, ‖Su (x s)‖ ≤ (eN uI p 1
   (fun t => ∑ r : Fin M, (ci p r : Q) * (bD Q (s r) * gtr r t))).toReal +
  e / W := by
  intro s; have Y : ∀ r : Fin M,
   eN uI p 1 ((Elg r).indicator (gr r)) ≤ ofReal (e / ((M : R) * W)) := fun r => by
   have hμ : uI (Elg r) ≤ ofReal δu := by
    have hm := au uI i (gr r) (A5 (C8 R) (J₁ : ℤ))
    rw [← ak p 1 (h7 r),← LS.on] at hm; have k6 : ‖Su (bl Q p (idx r))‖ ≤ ‖Su‖ * p := by
     simpa [bn Q p] using Su.le_opNorm (bl Q p (idx r))
    have k1 : Elg r = {t : R | ofReal ((2 : R) ^ (J₁ : ℤ)) < (‖gr r t‖₊ : R8)} := by
     ext t; simp only [Elg,pM,← oC,x0,oK (A5 (C8 R) _).le]
    have P := tM oF hm; rw [← k1,tU,tO (by positivity),tO (nN _),← tR] at P
    have k5 : (uI (Elg r)).toReal ^ (1 / p) ≤ ‖Su‖ * (2 : R) ^ (-(J₁ : ℤ)) := by
     rw [zpow_neg,← div_eq_mul_inv,le_div_iff₀' (by positivity)]
     nlinarith [gR k6 (A5 (C8 R) (J₁ : ℤ)).le]
    rw [← oT (mT _ (Elg r))]; refine oL (le_trans ?_ h8)
    have := rL (rP tN _) k5 i.le; rwa [← rM tN,one_div_mul_cancel i.ne',j9] at this
   have O : 0 ≤ δu := (rP (gN (nN Su) (A5 (C8 R) _).le) p).trans h8
   have h1 := b1 p O (gr r) hμ; have h2 : bY p δu (gr r) =
    bY p δu ((Su (bl Q p (idx r))).1 : R → Q) := by
    dsimp [bY]; simp_rw [ac (h7 r)]
   have n : bY p δu ((Su (bl Q p (idx r))).1 : R → Q) ≠ ⊤ := nT (Su (bl Q p (idx r))).2.ne
    (bZ p δu _)
   rw [h2,← oT n] at h1; exact h1.trans (oL (hδu (idx r)).le)
  have G : ((Su (x s)).1 : R → Q) =ᵐ[uI]
   fun t => (∑ r : Fin M, (ci p r : Q) * (bD Q (s r) * gtr r t)) + (∑ r : Fin M, (ci p r : Q) *
     (bD Q (s r) * (Elg r).indicator (gr r) t)) := by
   have k2 : Su (x s) = ∑ r : Fin M, ((ci p r : Q) * bD Q (s r)) • Su (bl Q p (idx r)) := by
    simp only [x,E1,map_smul]
   rw [k2]; have H : ∀ S : Finset (Fin M), ((∑ r ∈ S, ((ci p r : Q) * bD Q (s r)) • Su
    (bl Q p (idx r))).1 : R → Q) =ᵐ[uI]
     fun t => ∑ r ∈ S, (ci p r : Q) * (bD Q (s r) * gr r t) := fun S => by
    induction S using Finset.induction_on with
    | empty => simp_rw [sY]; exact D4
    | @insert r0 S C ih =>
     simp_rw [sI C]; let t0 := ((ci p r0 : Q) * bD Q (s r0)) • Su (bl Q p (idx r0))
     let ts := ∑ r ∈ S, ((ci p r : Q) * bD Q (s r)) • Su (bl Q p (idx r))
     have ha : ((t0 + ts).1 : R → Q) =ᵐ[uI] _ := aB t0.1 ts.1; have hb : (t0.1 : R → Q) =ᵐ[uI] _ :=
      aS ((ci p r0 : Q) * bD Q (s r0)) (Su (bl Q p (idx r0))).1
     filter_upwards [ha, hb, h7 r0, ih] with t a b c' d
     rw [a,pA,b,pS,c',d,qM,u4]
   filter_upwards [H Finset.univ] with t ht
   rw [ht,← sA]; refine sC rfl fun r _ => ?_; dsimp [gtr]; by_cases h : t ∈ Elg r
   · rw [F7 (not_not.mpr h) (gr r),iM h (gr r),u3,u3,zero_add]
   · rw [iM h (gr r),F7 h (gr r),u3,u3,u0]
  have v : eN uI p 1 (fun t => ∑ r : Fin M, (ci p r : Q) * (bD Q (s r) * gtr r t)) ≠ ⊤ := by
   refine nT (oF (r := p * ((M : R) * (2 : R) ^ (J₁ : ℤ))))
    ?_
   calc eN uI p 1
         (fun t => ∑ r : Fin M, (ci p r : Q) * (bD Q (s r) * gtr r t))
     ≤ eN uI p 1 (fun _ : R => (M : R) * (2 : R) ^ (J₁ : ℤ)) := al
         (g := fun _ : R => (M : R) * (2 : R) ^ (J₁ : ℤ)) p (aA _ fun t => (le_trans (nS _ _)
           ((sL (g := fun _ => (2 : R) ^ (J₁ : ℤ)) fun r _ => by
            have hw := cl p r; rw [y1,y1,rO,aP hw.1,bE,u1]; refine (gR hw.2 (nN _)).trans ?_
            rw [u1]; dsimp [gtr]; by_cases h : t ∈ Elg r
            · rw [F7 (not_not.mpr h) (gr r),y2]; positivity
            · rw [iM h (gr r)]; exact E4.mp h).trans_eq
              (by simp [Finset.sum_const,nsmul_eq_mul]))).trans (le_abs_self _))
     _ = ofReal (p * ((M : R) * (2 : R) ^ (J₁ : ℤ))) := by
         have hB : 0 ≤ (M : R) * (2 : R) ^ (J₁ : ℤ) := by positivity
         have hc := ap uI p ((M : R) * (2 : R) ^ (J₁ : ℤ))
          ((univ : Set R).indicator fun _ => (1 : R))
         have h1 := as uI i (univ : Set R) (1 : R)
         simp only [nnnorm_one, ENNReal.coe_one, u2, unitIntervalMeasure, rV, vO, v1, o1,
          ENNReal.one_rpow] at h1
         change eN uI p 1 (univ.indicator fun _ => (1 : R)) = _ at h1
         rw [show (fun _ : R => (M : R) * (2 : R) ^ (J₁ : ℤ)) = ((M : R) * (2 : R) ^ (J₁ : ℤ)) •
          (univ : Set R).indicator fun _ => (1 : R)
          by ext; simp, hc, h1, ← oC, x0,
          rN hB, ← oM hB, u5]
  have J : eN uI p 1 (fun t => ∑ r : Fin M, (ci p r : Q) *
    (bD Q (s r) * (Elg r).indicator (gr r) t)) ≤ ofReal (e / W) := by
   have k4 : ∀ S : Finset (Fin M), eN uI p 1
     (fun t => ∑ r ∈ S, (ci p r : Q) * (bD Q (s r) * (Elg r).indicator (gr r) t)) ≤
     ∑ r ∈ S, ofReal (e / ((M : R) * W)) := fun S => by
    induction S using Finset.induction_on with
    | empty =>
     simp_rw [sY]; exact (am (K := Q) uI p).le
    | @insert r0 S C ih =>
     simp_rw [sI C]; refine (az uI h9.le
      (((h6 r0).indicator (mV mK (h6 r0).norm)).const_mul _ |>.const_mul _).aemeasurable
      (sP S fun r _ => ((h6 r).indicator (mV mK (h6 r).norm)).const_mul _ |>.const_mul
       _).aemeasurable).trans (u9 ?_ ih)
     exact (al p (aA _ fun t => by
      have hw := cl p r0; rw [y1,y1,rO,aP hw.1,bE,u1]; exact (gR hw.2 (nN _)).trans
       (u1 _).le)).trans (Y r0)
   refine (k4 Finset.univ).trans_eq ?_
   rw [← q0 fun _ _ => by positivity]
   congr 1; simp only [sK,cU,j6,nM]; field_simp
  have hE : eN uI p 1 ((Su (x s)).1 : R → Q) ≤ eN uI p 1
    (fun t => ∑ r : Fin M, (ci p r : Q) * (bD Q (s r) * gtr r t)) +
   ofReal (e / W) := by
   rw [ak p 1 G]; exact (az uI h9.le (sP _ fun r _ => ((l r).const_mul _).const_mul _).aemeasurable
    (sP _ fun r _ => (((h6 r).indicator (mV mK (h6 r).norm)).const_mul _).const_mul
      _).aemeasurable).trans
    (u9 v9 J)
  have P := tM (j2.mpr ⟨v,oF⟩) hE; rwa [tA v oF,tO (by positivity),← LS.nd] at P
 have D : ∀ r t, ‖gtr r t‖ ≤ (2 : R) ^ (J₁ : ℤ) := fun r t => by
  dsimp [gtr]; by_cases h : t ∈ Elg r
  · rw [F7 (not_not.mpr h) (gr r),y2]; positivity
  · rw [iM h (gr r)]; exact E4.mp h
 have k3 := cI h9 hD hM J₁ gtr l D; have B : ∀ r j, cd j (gtr r) ⊆ cd j (gr r) := fun r j t ht => by
  by_cases h : t ∈ (Elg r)ᶜ
  · simpa only [gtr,cd,pM,iM h (gr r)] using ht
  · exfalso
    have h1 : (2 : R) ^ j < 0 := by simpa only [gtr,cd,pM,F7 h (gr r),y2] using ht.1
    exact E4.mpr (A5 (C8 R) j).le h1
 have w : ∀ j ∈ Finset.Ico (-(J₁ : ℤ)) (J₁ : ℤ), bG (fun s => (eN uI p 1
   (fun t => ∑ r : Fin M, (ci p r : Q) * (bD Q (s r) * (cd j (gtr r)).indicator (gtr r) t))).toReal)
    ≤
  (if j ∈ Finset.Ico (-(J0 : ℤ)) (J0 : ℤ) then ψMu j M else 4 * Kp * (2 : R) ^ j * (aHu j) ^ (1 / p)
   * cj p M) +
  Kp * (2 : R) ^ (j + 1) * ηH ^ (1 / p) * cj p M := by
  intro j hj; have X : ∀ r, Mb ((cd j (gtr r)).indicator (gtr r)) := fun r => (l r).indicator
   ((mV mK (l r).norm).inter (measurableSet_le (l r).norm mK))
  have A : ∀ r t, t ∉ cd j (gtr r) → (cd j (gtr r)).indicator (gtr r) t = 0 := fun r _ h => F7 h
   (gtr r)
  have o : ∀ r t, ‖(cd j (gtr r)).indicator (gtr r) t‖ ≤ (2 : R) ^ (j + 1) := fun r t => by
    by_cases h : t ∈ cd j (gtr r)
    · rw [iM h (gtr r)]; exact h.2
    · rw [F7 h (gtr r),y2]; positivity
  have f : ∀ r, uI (cd j (gtr r)) ≤
   ofReal (if 0 < aHu j then min 1 (2 * aHu j) else ηH) := fun r => by
   refine (mM (B r j)).trans ?_
   rw [← oT (mT _ _)]; exact oL (hh r j hj)
  have q : 0 ≤ Kp * (2 : R) ^ (j + 1) * ηH ^ (1 / p) * cj p M := gN (gN (gN u.le (by positivity))
    (rP hηH_pos.le _)) (z0.trans c)
  by_cases m : 0 < aHu j
  · simp only [x5 m] at f
    by_cases Z : j ∈ Finset.Ico (-(J0 : ℤ)) (J0 : ℤ)
    · rw [x5 Z]
      exact (hψMu_bd j Z m _ X _ f A o).trans (A6 q)
    · rw [x6 Z]
      refine (cz Q h9 hD hM (by positivity) (by positivity)
       (x4 _ _) _ X _ f A o).trans (le_trans ?_ (A6 q))
      have h1 : (min 1 (2 * aHu j)) ^ (1 / p) ≤ 2 * (aHu j) ^ (1 / p) :=
       (rL (by positivity) (x3 _ _) (by positivity)).trans
        (by rw [F9 z2 m.le]
            exact gR F (by positivity))
      have k8 : (2 : R) ^ (j + 1) = 2 * (2 : R) ^ j := by
       rw [zpow_add₀ (by norm_num),zpow_one]; ring
      rw [k8]
      calc Kp * (2 * (2 : R) ^ j) * (min 1 (2 * aHu j)) ^ (1 / p) * cj p M
        ≤ Kp * (2 * (2 : R) ^ j) * (2 * (aHu j) ^ (1 / p)) * cj p M := gR (gL h1 (by positivity))
             (z0.trans c)
        _ = 4 * Kp * (2 : R) ^ j * (aHu j) ^ (1 / p) * cj p M := by ring
  · simp only [x6 m] at f
    have T : ∀ r, uI (cd j (gtr r)) ≤ ofReal (min 1 ηH) := fun r => by
     rcases min_cases 1 ηH with ⟨he,_⟩ | ⟨he,_⟩
     · rw [he,o1]
       exact (mM (sU _)).trans_eq
        (by simp [unitIntervalMeasure,Real.volume_Ioo])
     · rw [he]; exact f r
    have k7 := (cz Q h9 hD hM (by positivity) (by positivity)
     (x4 _ _) _ X _ T A o).trans
     (gR (gL (rL (by positivity) (x3 _ _) (by positivity))
      (by positivity)) (z0.trans c))
    refine k7.trans (le_add_of_nonneg_left ?_)
    split_ifs
    · exact hψMu_nn j
    · exact gN (gN (gN (by positivity) (by positivity))
       (rP (hI j).1 _)) (z0.trans c)
 have k0 : (∑ j ∈ Finset.Ico (-(J₁ : ℤ)) (J₁ : ℤ),
  Kp * (2 : R) ^ (j + 1) * ηH ^ (1 / p) * cj p M) ≤ (e / W) * cj p M := by
  have h1 : (∑ j ∈ Finset.Ico (-(J₁ : ℤ)) (J₁ : ℤ), Kp * (2 : R) ^ (j + 1) * ηH ^ (1 / p) * cj p M)
   =
   (Kp * ηH ^ (1 / p) * ∑ j ∈ Finset.Ico (-(J₁ : ℤ)) (J₁ : ℤ), (2 : R) ^ (j + 1)) * cj p M := by
   rw [← sN,sM]; congr 1; exact sC rfl fun _ _ => by ring
  rw [h1]; refine gR (le_trans ?_ hηH_le) (z0.trans c); exact gL (by linarith)
   (gN u.le (rP hηH_pos.le _))
 have V : Finset.Ico (-(J0 : ℤ)) (J0 : ℤ) ⊆ Finset.Ico (-(J₁ : ℤ)) (J₁ : ℤ) := fun j hj => by
  have := mJ.mp hj; exact mJ.mpr ⟨by omega,by omega⟩
 have y : Finset.Ico (-(J₁ : ℤ)) (J₁ : ℤ) \ Finset.Ico (-(J0 : ℤ)) (J0 : ℤ) =
  Finset.Ico (-(J₁ : ℤ)) (-(J0 : ℤ)) ∪ Finset.Ico (J0 : ℤ) (J₁ : ℤ) := by
  ext j; simp only [Finset.mem_sdiff,Finset.mem_union,mJ]; omega
 have hY : (∑ j ∈ Finset.Ico (-(J₁ : ℤ)) (J₁ : ℤ),
  if j ∈ Finset.Ico (-(J0 : ℤ)) (J0 : ℤ) then ψMu j M else 4 * Kp * (2 : R) ^ j * (aHu j) ^ (1 / p)
   * cj p M) ≤
  (∑ j ∈ Finset.Ico (-(J0 : ℤ)) (J0 : ℤ), ψMu j M) + 4 * Kp * (e / W) * cj p M := by
  rw [← Finset.sum_sdiff V, sC rfl (s₂ := Finset.Ico (-(J0 : ℤ)) (J0 : ℤ)) (fun j hj => x5 hj),
   sC rfl (s₂ := Finset.Ico (-(J₁ : ℤ)) (J₁ : ℤ) \ Finset.Ico (-(J0 : ℤ)) (J0 : ℤ))
    (fun j hj => x6 (Finset.mem_sdiff.mp hj).2),
   y, add_comm]
  refine u8 ?_ _
  have h1 : (∑ j ∈ Finset.Ico (-(J₁ : ℤ)) (-(J0 : ℤ)) ∪ Finset.Ico (J0 : ℤ) (J₁ : ℤ), 4 * Kp *
   (2 : R) ^ j * (aHu j) ^ (1 / p) * cj p M) =
   4 * Kp * (∑ j ∈ Finset.Ico (-(J₁ : ℤ)) (-(J0 : ℤ)) ∪ Finset.Ico (J0 : ℤ) (J₁ : ℤ),
    (2 : R) ^ j * (aHu j) ^ (1 / p)) * cj p M := by
   rw [← sN,sM]; congr 1; exact sC rfl fun _ _ => by ring
  rw [h1]; exact gR
   (gL hO.le (by positivity)) (z0.trans c)
 have ka := (bL z).trans_eq (by rw [bJ,bI M (e / W)])
 have N := sL w; rw [sA] at N
 have h1 : e / W ≤ (e / W) * cj p M := H5 (by positivity) c
 have h2 : (M : R) * p * (2 : R) ^ (-(J₁ : ℤ)) ≤ (e / W) * cj p M := ho.le.trans h1; linarith
private lemma cM {K Fm : Type*} [RK K] [NG Fm] [NS K Fm] [CS Fm] {p : ℝ} (hI : 1 < p) (hY : p ≤ 2)
 [Fact (1 ≤ p)]
 (coord : be K p →L[K] PT K (bf K p) Fm)
 {M d L J : ℕ} (hM : 1 ≤ M)
 {ε D Tnorm δ q : ℝ} (hε_pos : 0 < ε) (h6 : 0 < D) (h9 : 0 ≤ Tnorm) (hη_pos : 0 < q)
 (bF : Fin d → Fm) (slF : Fin d → be K p →L[K] bf K p)
 (hsl : ∀ z, coord z = ∑ i : Fin d, PT.tm (slF i z) (bF i))
 (hδ_sum : ∀ k, (∑ i : Fin d, ‖bF i‖ * (bY p δ ((slF i (bl K p k)).1 : ℝ → K)).toReal) < ε /
  ((M : ℝ) * D))
 (ym : Fin L → Fm) (hym : ∀ l, ‖ym l‖ = 1) (idx : Fin M → ℕ)
 (fm : Fin M → Fin L → bf K p)
 (hG : ∀ r, coord (bl K p (idx r)) = ∑ l : Fin L, PT.tm (fm r l) (ym l))
 (hD : ∀ r l, ‖fm r l‖ ≤ 2 * Tnorm * p)
 (gM : Fin M → Fin L → ℝ → K) (ho : ∀ r l, Mb (gM r l))
 (h7 : ∀ r l, ((fm r l).1 : ℝ → K) =ᵐ[uI] gM r l)
 (hh : (L : ℝ) * (2 * Tnorm * (2 : ℝ) ^ (-(J : ℤ))) ^ p ≤ δ / (M : ℝ))
 (hW : (L : ℝ) * (M : ℝ) * p * (2 : ℝ) ^ (-(J : ℤ)) < ε / D)
 (hη_eq : q = (ε / (D * ((L : ℝ) + 1) * ck p *
  (1 + ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), (2 : ℝ) ^ (j + 1)))) ^ p)
 (aMm : Fin L → {j : ℤ // j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ)} → ℝ)
 (h8 : ∀ l j, 0 ≤ aMm l j)
 (hO : ∀ r l (j : {j : ℤ // j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ)}), ce j.1 (gM r l) ≤
  if 0 < aMm l j then min 1 (2 * aMm l j) else q) :
 bG (fun s => ‖coord (∑ r : Fin M, ((ci p r : K) * bD K (s r)) • bl K p (idx r))‖) ≤
  (3 * (ε / D) + 4 * ck p * ∑ l : Fin L, ∑ j : {j : ℤ // j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ)},
    (2 : ℝ) ^ j.1 * (aMm l j) ^ (1 / p)) * cj p M := by
 have _ := h9; have m : 0 < p := z1.trans hI
 have U : 0 < M := Nat.lt_of_lt_of_le z1 hM; have C : (0 : ℝ) < M := cP.mpr U
 set Kp : ℝ := ck p; have u : 0 < Kp := cn hI
 have o : 1 ≤ cj p M := cm hI.le hM; have H : (2 : ℝ) ^ (1 / p) ≤ 2 := by
  simpa using rE (by norm_num : (1 : ℝ) ≤ 2)
   ((v5 m).mpr hI.le)
 let x : (Fin M → Bool) → be K p := fun s => ∑ r : Fin M, ((ci p r : K) * bD K (s r)) • bl K p
  (idx r)
 set Um : Set ℝ := ⋃ (r : Fin M) (l : Fin L), {t : ℝ | (2 : ℝ) ^ (J : ℤ) < ‖gM r l t‖}
 have Y : MT Um := MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun l => mV mK (ho r l).norm
 have k8 : uI Um ≤ ofReal δ := by
  have N : ∀ (r : Fin M) (l : Fin L), uI {t : ℝ | (2 : ℝ) ^ (J : ℤ) < ‖gM r l t‖} ≤
    ofReal ((2 * Tnorm * (2 : ℝ) ^ (-(J : ℤ))) ^ p) := fun r l => by
   have hm := au uI m (gM r l) (A5 (C8 ℝ) (J : ℤ))
   rw [← ak p 1 (h7 r l),← LS.on] at hm; have kt := hD r l
   have kc : {t : ℝ | (2 : ℝ) ^ (J : ℤ) < ‖gM r l t‖} =
    {t : ℝ | ofReal ((2 : ℝ) ^ (J : ℤ)) < (‖gM r l t‖₊ : R8)} := by
    ext t; simp only [pM,← oC,x0,oK (A5 (C8 ℝ) _).le]
   have k3 := tM oF hm; rw [← kc,tU,tO (by positivity),tO (nN _),← tR] at k3
   have kf : (uI {t : ℝ | (2 : ℝ) ^ (J : ℤ) < ‖gM r l t‖}).toReal ^ (1 / p) ≤
    2 * Tnorm * (2 : ℝ) ^ (-(J : ℤ)) := by
    rw [zpow_neg,← div_eq_mul_inv,le_div_iff₀' (by positivity)]
    nlinarith [gR kt (A5 (C8 ℝ) (J : ℤ)).le]
   rw [← oT (mT _ _)]; refine oL ?_
   have := rL (rP tN _) kf m.le; rwa [← rM tN,one_div_mul_cancel m.ne',j9] at this
  calc uI Um
    ≤ ∑ r : Fin M, uI (⋃ l : Fin L, {t : ℝ | (2 : ℝ) ^ (J : ℤ) < ‖gM r l t‖}) := q6 _ _
    _ ≤ ∑ r : Fin M, ∑ l : Fin L, uI {t : ℝ | (2 : ℝ) ^ (J : ℤ) < ‖gM r l t‖} := sL
        fun _ _ => q6 _ _
    _ ≤ ∑ _ : Fin M, ∑ _ : Fin L, ofReal ((2 * Tnorm * (2 : ℝ) ^ (-(J : ℤ))) ^ p) := sL
        fun r _ => sL fun l _ => N r l
    _ = ofReal ((M : ℝ) * ((L : ℝ) * (2 * Tnorm * (2 : ℝ) ^ (-(J : ℤ))) ^ p)) := by
        simp only [sK,cU,j6,nM]; rw [oM (cA M),oM (cA L)]; simp [ENNReal.ofReal_natCast]
    _ ≤ ofReal δ := oL (by
        have := gL hh C.le; rwa [H6 _ C.ne'] at this)
 let rU := bA K p Um Y; let rUc := bA K p Umᶜ Y.compl
 let Pm := PT.mp rU (ContinuousLinearMap.id K Fm); let Qm := PT.mp rUc (ContinuousLinearMap.id K Fm)
 have ku : ∀ z, z = Pm z + Qm z := by
  have k5 : ContinuousLinearMap.id K (PT K (bf K p) Fm) = Pm + Qm := PT.et fun f y => by
    simp only [D2,add_apply,Pm,Qm,PT.mt,rU,rUc]; have km : rU f + rUc f = f := by
     simpa only [rU,rUc,add_apply,D2] using x8 (fun L => L f) (bB K p Um Y)
    change PT.tm f y = PT.tm (rU f) y + PT.tm (rUc f) y
    rw [← add_apply,← map_add (PT.tm (𝕜 := K) (E := bf K p) (F := Fm))]
    exact x8 (fun g => PT.tm g y) km.symm
  exact fun z => congrFun (x8 DFunLike.coe k5) z
 have W : ∀ s : Fin M → Bool, ‖Pm (coord (x s))‖ ≤ ε / D := fun s => by
  have Q : Pm (coord (x s)) = ∑ i : Fin d, PT.tm (rU (slF i (x s))) (bF i) := by
   rw [hsl (x s),E1]; exact sC rfl fun i _ => by simp [Pm,PT.mt]
  rw [Q]; refine (nS _ _).trans ?_; simp_rw [PT.nt]; have ko : ∀ i : Fin d, ‖rU (slF i (x s))‖ ≤
   ∑ r : Fin M, (bY p δ ((slF i (bl K p (idx r))).1 : ℝ → K)).toReal :=
   fun i => by
    simp only [x,E1,map_smul]; refine (nS _ _).trans (sL fun r _ => ?_)
    rw [y3,y1,rO,aP (cl p r).1,bE,u2]; refine (gR (cl p r).2 (nN _)).trans ?_
    rw [u1]; set g := slF i (bl K p (idx r)); have X : 0 ≤ δ := by
     have h0 : 0 ≤ δ / (M : ℝ) := (gN (cA L) (rP (gN (gN z2 h9) (A5 (C8 ℝ) _).le) p)).trans hh
     simpa only [div_mul_cancel₀ _ C.ne'] using gN h0 C.le
    have h1 := b1 p X (g.1 : ℝ → K) k8; have ka : bY p δ (g.1 : ℝ → K) ≠ ⊤ := nT g.2.ne (bZ p δ _)
    have k3 := tM ka h1; have kv : ((rU g).1 : ℝ → K) =ᵐ[uI] Um.indicator (g.1 : ℝ → K) := aK _ _
    rwa [← ak p 1 kv,← LS.nd] at k3
  calc (∑ i : Fin d, ‖rU (slF i (x s))‖ * ‖bF i‖)
    ≤ ∑ i : Fin d, ‖bF i‖ * ∑ r : Fin M, (bY p δ ((slF i (bl K p (idx r))).1 : ℝ → K)).toReal :=
        sL fun i _ => by
         rw [u5]; exact gL (ko i) (nN _)
    _ = ∑ r : Fin M, ∑ i : Fin d, ‖bF i‖ *
        (bY p δ ((slF i (bl K p (idx r))).1 : ℝ → K)).toReal := by
        simp_rw [sM]; exact B8
    _ ≤ ∑ _ : Fin M, ε / ((M : ℝ) * D) := sL fun r _ => (hδ_sum (idx r)).le
    _ = ε / D := by
        simp only [sK,cU,j6,nM]; field_simp
 let c : Fin L → Fin M → ℝ → K := fun l r => Umᶜ.indicator (gM r l)
 have n : ∀ l r, Mb (c l r) := fun l r => (ho r l).indicator Y.compl
 have G : ∀ l r t, ‖c l r t‖ ≤ (2 : ℝ) ^ (J : ℤ) := fun l r t => by
  dsimp [c]; by_cases h : t ∈ Umᶜ
  · rw [iM h (gM r l)]
    exact E4.mp fun kk => h (uM.mpr ⟨r, uM.mpr ⟨l,kk⟩⟩)
  · rw [F7 h (gM r l),y2]; positivity
 have Z : ∀ s : Fin M → Bool, ‖Qm (coord (x s))‖ ≤ ∑ l : Fin L, (eN uI p 1
   (fun t => ∑ r : Fin M, (ci p r : K) * (bD K (s r) * c l r t))).toReal := fun s => by
  have Q : Qm (coord (x s)) = ∑ l : Fin L, PT.tm
   (∑ r : Fin M, ((ci p r : K) * bD K (s r)) • rUc (fm r l)) (ym l) := by
   simp only [x,E1,map_smul]; simp_rw [hG,E1,sD]; rw [B8]; refine sC rfl fun l _ => ?_
   refine (sC (g := fun r => ((ci p r : K) * bD K (s r)) • PT.tm (rUc (fm r l)) (ym l)) rfl
    fun r _ => ?_).trans ?_
   · exact x8 (_ • ·)
      (by dsimp [Qm]; rw [PT.mt,D2])
   · symm; simp only [sum_apply,smul_apply]
  rw [Q]; refine (nS _ _).trans (sL fun l _ => ?_)
  rw [PT.nt,hym l,u2,LS.nd]; refine v0 (x8 ENNReal.toReal (ak p 1 ?_))
  have ke : ∀ S : Finset (Fin M), ((∑ r ∈ S, ((ci p r : K) * bD K (s r)) • rUc (fm r l)).1 : ℝ → K)
    =ᵐ[uI]
    fun t => ∑ r ∈ S, (ci p r : K) * (bD K (s r) * c l r t) := fun S => by
   induction S using Finset.induction_on with
   | empty => simp_rw [sY]; exact D4
   | @insert r0 S k9 ih =>
    simp_rw [sI k9]; let u₀ := ((ci p r0 : K) * bD K (s r0)) • rUc (fm r0 l)
    let us := ∑ r ∈ S, ((ci p r : K) * bD K (s r)) • rUc (fm r l)
    have ha : ((u₀ + us).1 : ℝ → K) =ᵐ[uI] _ := aB u₀.1 us.1; have hb : (u₀.1 : ℝ → K) =ᵐ[uI] _ :=
     aS ((ci p r0 : K) * bD K (s r0)) (rUc (fm r0 l)).1
    have kj : ((rUc (fm r0 l)).1 : ℝ → K) =ᵐ[uI] Umᶜ.indicator ((fm r0 l).1 : ℝ → K) := aK _ _
    filter_upwards [ha, hb, kj, h7 r0 l, ih] with t a b c' d e
    rw [a,pA,b,pS,c',e,qM,u4]; dsimp [c]; by_cases h : t ∈ Umᶜ
    · rw [iM h _,iM h _,d]
    · rw [F7 h _,F7 h _]
  exact ke Finset.univ
 have V : ∀ l : Fin L, bG (fun s => (eN uI p 1
   (fun t => ∑ r : Fin M, (ci p r : K) * (bD K (s r) * c l r t))).toReal) ≤
  (M : ℝ) * p * (2 : ℝ) ^ (-(J : ℤ)) +
  (4 * Kp * (∑ j : {j : ℤ // j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ)}, (2 : ℝ) ^ j.1 * (aMm l j) ^
   (1 / p)) +
   Kp * q ^ (1 / p) * (∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), (2 : ℝ) ^ (j + 1))) *
   cj p M := fun l => by
  have k0 := cI hI hY hM J (c l) (n l) (G l); rw [← B3 (Finset.Ico (-(J : ℤ)) (J : ℤ))] at k0
  have kq : ∀ j : {j : ℤ // j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ)}, bG (fun s => (eN uI p 1
    (fun t => ∑ r : Fin M, (ci p r : K) *
     (bD K (s r) * (cd j.1 (c l r)).indicator (c l r) t))).toReal) ≤
   (4 * Kp * (2 : ℝ) ^ j.1 * (aMm l j) ^ (1 / p) +
    Kp * (2 : ℝ) ^ (j.1 + 1) * q ^ (1 / p)) * cj p M := fun j => by
   have kl : ∀ r, Mb ((cd j.1 (c l r)).indicator (c l r)) := fun r => (n l r).indicator
    ((mV mK (n l r).norm).inter (measurableSet_le (n l r).norm mK))
   have kb : ∀ r, cd j.1 (c l r) ⊆ cd j.1 (gM r l) := fun r t ht => by
    dsimp [c] at ht; by_cases h : t ∈ Umᶜ
    · simpa only [c,cd,pM,iM h (gM r l)] using ht
    · rw [cd,pM,F7 h (gM r l),y2] at ht
      linarith [ht.1, A5 (by norm_num : (0 : ℝ) < 2) j.1]
   set A : ℝ := min 1 (if 0 < aMm l j then min 1 (2 * aMm l j) else q)
   have k2 : 0 ≤ A := le_min z0 (by split_ifs <;> positivity)
   have k7 : ∀ r, uI (cd j.1 (c l r)) ≤ ofReal A := fun r => by
     rcases min_cases 1 (if 0 < aMm l j then min 1 (2 * aMm l j) else q) with ⟨he,_⟩ | ⟨he,_⟩
     · rw [show A = 1 from he,o1]
       exact (mM (sU _)).trans_eq
        (by simp [unitIntervalMeasure,Real.volume_Ioo])
     · rw [show A = _ from he]
       refine (mM (kb r)).trans ?_
       rw [← oT (mT _ _)]; exact oL (hO r l j)
   have hu := cz K hI hY hM (R := (2 : ℝ) ^ (j.1 + 1)) (by positivity)
    k2 (x4 _ _) _ kl _ k7 (fun r _ h => F7 h (c l r))
    (fun r t => by
     by_cases h : t ∈ cd j.1 (c l r)
     · rw [iM h (c l r)]; exact h.2
     · rw [F7 h (c l r),y2]; positivity)
   refine hu.trans (gR ?_ (z0.trans o))
   by_cases ha : 0 < aMm l j
   · have k4 : A ≤ 2 * aMm l j := by
      refine (x3 1 _).trans ?_
      rw [x5 ha]; exact x3 1 _
     have B : A ^ (1 / p) ≤ 2 * (aMm l j) ^ (1 / p) := (rL k2 k4 (oD.mpr m).le).trans
       (by rw [F9 z2 ha.le]
           exact gR H (by positivity))
     have ks : (2 : ℝ) ^ (j.1 + 1) = 2 * (2 : ℝ) ^ j.1 := by
      rw [zpow_add₀ (by norm_num),zpow_one]; ring
     have h1 : Kp * (2 : ℝ) ^ (j.1 + 1) * A ^ (1 / p) ≤
      4 * Kp * (2 : ℝ) ^ j.1 * (aMm l j) ^ (1 / p) := by
      rw [ks]; exact (gL B (by positivity)).trans_eq (by ring)
     exact h1.trans (A6 (gN (gN u.le (by positivity))
      (rP hη_pos.le _)))
   · have B : A ^ (1 / p) ≤ q ^ (1 / p) := rL k2 ((x3 _ _).trans (by rw [x6 ha])) (by positivity)
     exact (gL B (by positivity)).trans
      (le_add_of_nonneg_left (gN (gN (by positivity) (by positivity))
       (rP (h8 l j) _)))
  refine k0.trans (u8 ?_ _)
  refine (sL fun j _ => kq j).trans_eq ?_
  rw [← sN,sA]; congr 1; congr 1
  · rw [sM]; exact sC rfl fun _ _ => by ring
  · rw [sM,← B3 (Finset.Ico (-(J : ℤ)) (J : ℤ))]
    exact sC rfl fun _ _ => by ring
 have kp : ∀ s : Fin M → Bool, ‖coord (x s)‖ ≤ ε / D + ∑ l : Fin L, (eN uI p 1
   (fun t => ∑ r : Fin M, (ci p r : K) * (bD K (s r) * c l r t))).toReal :=
  fun s => by rw [ku (coord (x s))]; exact (nA _ _).trans (u9 (W s) (Z s))
 have h1 := (bL kp).trans_eq (by rw [bJ,bI M (ε / D),bK])
 have h2 := sL fun l (_ : l ∈ Finset.univ) => V l; simp only [sA,← sN] at h2
 have kn : (∑ _ : Fin L, (M : ℝ) * p * (2 : ℝ) ^ (-(J : ℤ))) ≤ (ε / D) * cj p M := by
  simp only [sK,cU,j6,nM,← u4]; exact hW.le.trans (H5 (by positivity) o)
 have O : (∑ _ : Fin L, Kp * q ^ (1 / p) *
  ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), (2 : ℝ) ^ (j + 1)) ≤ ε / D := by
  set Sj : ℝ := ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), (2 : ℝ) ^ (j + 1)
  have P : 0 ≤ Sj := sG fun _ _ => (A5 (C8 ℝ) _).le
  have v : 0 < 1 + Sj := H4 z1 P
  have k6 : 0 < ε / (D * ((L : ℝ) + 1) * Kp * (1 + Sj)) := v4 hε_pos (u7 (u7 (u7 h6 (C6 L)) u) v)
  have kd : q ^ (1 / p) = ε / (D * ((L : ℝ) + 1) * Kp * (1 + Sj)) := by
   rw [hη_eq,← rM k6.le,mul_one_div_cancel m.ne',j9]
  simp only [sK,cU,j6,nM,kd]; have ki : Kp ≠ 0 := u.ne'
  have kr : D ≠ 0 := h6.ne'; have w : (0 : ℝ) < (L : ℝ) + 1 := C6 L
  have kh : (L : ℝ) + 1 ≠ 0 := w.ne'; have kg : 1 + Sj ≠ 0 := v.ne'
  have k5 : (L : ℝ) * (Kp * (ε / (D * ((L : ℝ) + 1) * Kp * (1 + Sj))) * Sj) =
   (ε / D) * ((L : ℝ) / ((L : ℝ) + 1)) * (Sj / (1 + Sj)) := by field_simp
  rw [k5]; have h1 : (L : ℝ) / ((L : ℝ) + 1) ≤ 1 := (v5 w).mpr (A6 z0)
  have h2 : Sj / (1 + Sj) ≤ 1 := (v5 v).mpr (le_add_of_nonneg_left z0)
  calc (ε / D) * ((L : ℝ) / ((L : ℝ) + 1)) * (Sj / (1 + Sj))
    ≤ (ε / D) * 1 * 1 := mul_le_mul (gL h1 (v4 hε_pos h6).le) h2 (div_nonneg P v.le)
        (gN (v4 hε_pos h6).le z0)
    _ = ε / D := by ring
 have kw : (∑ l : Fin L, bG (fun s => (eN uI p 1
  (fun t => ∑ r : Fin M, (ci p r : K) * (bD K (s r) * c l r t))).toReal)) ≤
  (2 * (ε / D) + 4 * Kp * ∑ l : Fin L, ∑ j : {j : ℤ // j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ)},
    (2 : ℝ) ^ j.1 * (aMm l j) ^ (1 / p)) * cj p M := by
  have h4 : (∑ l : Fin L, 4 * Kp * ∑ j : {j : ℤ // j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ)}, (2 : ℝ) ^ j.1
   * (aMm l j) ^ (1 / p)) =
   4 * Kp * ∑ l : Fin L, ∑ j : {j : ℤ // j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ)},
    (2 : ℝ) ^ j.1 * (aMm l j) ^ (1 / p) := (sM _ _ _).symm
  have T : (∑ _ : Fin L, Kp * q ^ (1 / p) * ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), (2 : ℝ) ^ (j + 1))
   * cj p M ≤
   (ε / D) * cj p M :=
   gR O (z0.trans o)
  rw [h4,add_mul] at h2
  have k1 : ((4 * Kp * ∑ l : Fin L, ∑ j : {j : ℤ // j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ)}, (2 : ℝ) ^
   j.1 * (aMm l j) ^ (1 / p)) * cj p M) +
   (∑ _ : Fin L, Kp * q ^ (1 / p) * ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), (2 : ℝ) ^ (j + 1)) * cj p M
    ≤
   ((4 * Kp * ∑ l : Fin L, ∑ j : {j : ℤ // j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ)},
    (2 : ℝ) ^ j.1 * (aMm l j) ^ (1 / p)) * cj p M) + (ε / D) * cj p M :=
   u8 T _
  have h3 : (ε / D) * cj p M +
   (((4 * Kp * ∑ l : Fin L, ∑ j : {j : ℤ // j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ)}, (2 : ℝ) ^ j.1 *
    (aMm l j) ^ (1 / p)) * cj p M) + (ε / D) * cj p M) =
   (2 * (ε / D) + 4 * Kp * ∑ l : Fin L, ∑ j : {j : ℤ // j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ)},
    (2 : ℝ) ^ j.1 * (aMm l j) ^ (1 / p)) * cj p M := by ring
  exact (h2.trans (by
   convert u9 kn k1 using 1; simp only [← sN])).trans_eq h3
 have kx : ε / D ≤ (ε / D) * cj p M := H5 (v4 hε_pos h6).le o; linarith
private lemma cM2 {K : Type*} [RK K] {E : ℕ → Type*} [∀ m, NG (E m)] [∀ m, NS K (E m)] {p d : R}
 [Fact (1 ≤ p)] {M N' : ℕ} (hd : 0 ≤ d) (hM : 0 < (M : R)) (hc : 1 ≤ cj p M)
 (cM : ∀ m, be K p →L[K] E m) (hw : ∀ z, Sm fun m => ‖cM m z‖) (idx : Fin M → ℕ)
 (hk : ∀ r, (∑' m, ‖cM (m + N') (bl K p (idx r))‖) ≤ d / (M : R)) (s : Fin M → Bool) :
 (∑' m, ‖cM (m + N') (∑ r : Fin M, ((ci p r : K) * bD K (s r)) • bl K p (idx r))‖) ≤
  d * cj p M := by
 refine ((G9 (fun m => ?_) ((hw _).comp_injective (D3 N'))
  (summable_sum fun r _ => (hw _).comp_injective (D3 N'))).trans_eq
  (Summable.tsum_finsetSum fun r _ => (hw _).comp_injective (D3 N'))).trans
  (((sL fun r _ => hk r).trans_eq (by rw [sK,cU,j6,nM,H6 _ hM.ne'])).trans (H5 hd hc))
 simp only [E1,map_smul]; refine (nS _ _).trans (sL fun r _ => ?_)
 have h := cl p r; rw [y3,y1,rO,aP h.1,bE,u2]; exact (gR h.2 (nN _)).trans_eq (u1 _)
private lemma cM3 {p d W Kp : R} (hp : 0 < p) (hd : 0 < d) (hW : 0 < W) (hK : 0 < Kp) (J : ℕ) :
 Kp * ((d / (W * Kp * (1 + ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), (2 : R) ^ (j + 1)))) ^ p) ^
  (1 / p) * (1 + ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), (2 : R) ^ (j + 1)) = d / W := by
 set S : R := 1 + ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), (2 : R) ^ (j + 1)
 have h1 : 0 < S := H4 z1 (sG fun _ _ => (A5 (C8 R) _).le)
 rw [← rM (v4 hd (u7 (u7 hW hK) h1)).le,mul_one_div_cancel hp.ne',j9]
 have := hK.ne'; have := hW.ne'; have := h1.ne'; field_simp
private lemma cM4 {U M : ℕ} {d W Kp C : R} (hd : 0 < d) (hW : 0 < W) (hK : 0 < Kp) (hC : 1 ≤ C)
 (Y : Fin U → R) (hY0 : ∀ u, 0 ≤ Y u) (hYW : (∑ u, Y u) ≤ W) (S : Fin U → (Fin M → Bool) → R)
 (F : (Fin M → Bool) → R) (hF : ∀ s, F s ≤ ∑ u, Y u * S u s) (P : Fin U → R)
 (hP : (∑ u, Y u * P u) ≤ d * C) (hS : ∀ u, bG (S u) ≤ P u + ((4 * Kp + 3) * (d / W)) * C) :
 bG F ≤ (8 * Kp + 4) * d * C := by
 have h1 : bG F ≤ ∑ u, Y u * bG (S u) := (bL hF).trans_eq ((bK _ _).trans (sC rfl fun u _ => by
  simp only [bG,sM]; exact sC rfl fun _ _ => by ring))
 have h2 : (∑ u, Y u * bG (S u)) ≤ (∑ u, Y u * P u) + (∑ u, Y u) * (((4 * Kp + 3) * (d / W)) * C) :=
  by rw [sN,← sA]; exact sL fun u _ => (gL (hS u) (hY0 u)).trans_eq (by ring)
 have h3 : (∑ u, Y u) * (((4 * Kp + 3) * (d / W)) * C) ≤ (4 * Kp + 3) * d * C :=
  (show _ = ((∑ u, Y u) / W) * ((4 * Kp + 3) * d * C) by ring).trans_le <|
   (gR ((v5 hW).mpr hYW) (by positivity)).trans_eq (u1 _)
 nlinarith [gN hd.le (z0.trans hC)]
private lemma cM5 {c Kp d C b : R} (hc : 0 < c) (hK : 0 < Kp) (hC : 1 ≤ C)
 (hd : d = c / (32 * Kp + 10)) (h1 : c * C ≤ b)
 (h2 : b ≤ ((8 * Kp + 4) * d * C + (16 * Kp + 3) * d * C) + d * C) : False := by
 have h3 : (24 * Kp + 8) * d < c := by
  rw [hd,mul_div_assoc',div_lt_iff₀ (by linarith)]; nlinarith
 exact E4.mpr (h1.trans (h2.trans_eq (by ring))) (E3 h3 (z1.trans_le hC))
private lemma cM6 {U : ℕ} {p e : R} (he : 0 < e) (aH : Fin U → ℤ → R) (B : Fin U → R)
 (hP : ∀ u j, 0 ≤ aH u j)
 (hk : ∀ u (F : Finset ℤ), (∑ j ∈ F, (2 : R) ^ j * (aH u j) ^ (1 / p)) ≤ B u) :
 ∃ J0 : ℕ, ∀ (u : Fin U) (J₁ : ℕ), J0 ≤ J₁ →
  (∑ j ∈ Finset.Ico (-(J₁ : ℤ)) (-(J0 : ℤ)) ∪ Finset.Ico (J0 : ℤ) (J₁ : ℤ),
   (2 : R) ^ j * (aH u j) ^ (1 / p)) < e := by
 have hY : ∀ u : Fin U, ∃ Ju : ℕ, ∀ J₁ : ℕ, Ju ≤ J₁ →
  (∑ j ∈ Finset.Ico (-(J₁ : ℤ)) (-(Ju : ℤ)) ∪ Finset.Ico (Ju : ℤ) (J₁ : ℤ),
   (2 : R) ^ j * (aH u j) ^ (1 / p)) < e := fun u => by
  have kd : Sm (fun j : ℤ => (2 : R) ^ j * (aH u j) ^ (1 / p)) :=
   summable_of_sum_le (fun j => gN (by positivity) (rP (hP u j) _)) (hk u)
  obtain ⟨F0,zK⟩ := Filter.eventually_atTop.mp (kd.hasSum.eventually (Metric.ball_mem_nhds _ he))
  set Ju : ℕ := F0.sup (fun j : ℤ => j.natAbs) + 1
  have kK : F0 ⊆ Finset.Ico (-(Ju : ℤ)) (Ju : ℤ) := fun j hj => by
   have := Gf (f := fun i : ℤ => i.natAbs) hj; exact mJ.mpr ⟨by omega,by omega⟩
  refine ⟨Ju,fun J₁ _ => ?_⟩
  set T' := Finset.Ico (-(J₁ : ℤ)) (-(Ju : ℤ)) ∪ Finset.Ico (Ju : ℤ) (J₁ : ℤ)
  have zn : Disjoint F0 T' := I2.mpr fun j zH zD => by
   have := mJ.mp (kK zH); rcases Finset.mem_union.mp zD with h2 | h2 <;> have := mJ.mp h2 <;> omega
  have h1 := zK F0 (Finset.Subset.refl F0)
  rw [j0,abs_of_nonpos (sub_nonpos.mpr (kd.sum_le_tsum F0 fun j _ =>
   gN (by positivity) (rP (hP u j) _))),neg_sub] at h1
  have h2 : (∑ j ∈ F0, (2 : R) ^ j * (aH u j) ^ (1 / p)) +
   (∑ j ∈ T', (2 : R) ^ j * (aH u j) ^ (1 / p)) ≤ ∑' j, (2 : R) ^ j * (aH u j) ^ (1 / p) := by
   rw [← Finset.sum_union zn]; exact kd.sum_le_tsum _ fun j _ => gN (by positivity) (rP (hP u j) _)
  linarith
 choose Ju zP using hY; refine ⟨Finset.univ.sup Ju,fun u J₁ zf => ?_⟩
 have hJu : Ju u ≤ Finset.univ.sup Ju := Gf (mU u)
 refine (B7 (fun j hj => ?_) fun j _ _ => gN (by positivity) (rP (hP u j) _)).trans_lt
  (zP u J₁ (hJu.trans zf))
 rcases Finset.mem_union.mp hj with h | h <;> have := mJ.mp h
 · exact Finset.mem_union_left _ (mJ.mpr ⟨by omega,by omega⟩)
 · exact Finset.mem_union_right _ (mJ.mpr ⟨by omega,by omega⟩)
private lemma cM7 (K : Type*) [RK K] {p : R} [Fact (1 ≤ p)] (h6 : 1 < p) (ky : p ≤ 2) (a : R)
 (j : ℤ) :
 ∃ ψM : ℕ → R, (∀ M, 0 ≤ ψM M) ∧ Tendsto (fun M => ψM M / cj p M) atTop (𝓝 0) ∧
  (0 < a → ∀ {M : ℕ} (_ : 1 ≤ M) (h : Fin M → R → K), (∀ r, Mb (h r)) → ∀ E : Fin M → Set R,
   (∀ r, uI (E r) ≤ ofReal (min 1 (2 * a))) → (∀ r t, t ∉ E r → h r t = 0) →
   (∀ r t, ‖h r t‖ ≤ (2 : R) ^ (j + 1)) →
   bG (fun s => (eN uI p 1 (fun t => ∑ r : Fin M, (ci p r : K) * (bD K (s r) * h r t))).toReal) ≤
    ψM M) := by
 by_cases kk : 0 < a
 · obtain ⟨ψM,ht,hb⟩ := cB K h6 ky ((2 : R) ^ (j + 1)) (min 1 (2 * a)) (by positivity)
    (lt_min z1 (by linarith)) (x4 _ _)
   refine ⟨fun M => max 0 (ψM M),fun _ => x2 _ _,?_,fun _ _ hM h hm E kJ ki kM =>
    (hb hM h hm E kJ ki kM).trans (x1 _ _)⟩
   have zs : Tendsto (fun M : ℕ => max (0 : R) (ψM M / cj p M)) atTop (𝓝 (max 0 0)) :=
    tendsto_const_nhds.max ht
   simp only [max_self] at zs; refine zs.congr' (eventually_atTop.mpr ⟨1,fun M hM => ?_⟩)
   have zq : 0 < cj p M := z1.trans_le (cm h6.le hM); dsimp only; by_cases hψ : 0 ≤ ψM M
   · rw [max_eq_right hψ,max_eq_right (div_nonneg hψ zq.le)]
   · rw [max_eq_left (le_of_not_ge hψ),zero_div,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hψ) zq.le)]
 · exact ⟨fun _ => 0,fun _ => v9,by simp,fun h => absurd h kk⟩
private lemma cM8 {B : R} (hB : 0 < B) : ∃ J : ℕ, (2 : R) ^ (-(J : ℤ)) < B := by
 obtain ⟨J,hJ⟩ := exists_nat_gt (1 / B); refine ⟨J,?_⟩
 rw [zpow_neg,zpow_natCast,inv_lt_comm₀ (by positivity) hB]
 have : (J : R) < (2 : R) ^ J := by exact_mod_cast Nat.lt_two_pow_self
 linarith [v3 B ▸ hJ]
private lemma cM9 {seq : ℕ → R} {a z : R} (kL : ∀ n, seq n ∈ Icc (0 : R) 1)
 (ht : Tendsto seq atTop (𝓝 a)) (hη : 0 < z) :
 ∃ n0 : ℕ, ∀ n ≥ n0, seq n ≤ (if 0 < a then min 1 (2 * a) else z) := by
 by_cases ha : 0 < a
 · simp only [x5 ha]; by_cases zF : a < 1
   · obtain ⟨n0,ka⟩ := (tP.mp ht) (min 1 (2 * a) - a) (sub_pos.mpr (lt_min zF (by linarith)))
     exact ⟨n0,fun n hn => by have := ka n hn; rw [j0,abs_lt] at this; linarith⟩
   · exact ⟨0,fun n _ => (kL n).2.trans (le_min v9 (by linarith))⟩
 · simp only [x6 ha]; have zL : a = 0 := v8 (E4.mp ha) (ge_of_tendsto ht (j8 fun n => (kL n).1))
   subst zL; obtain ⟨n0,ka⟩ := (tP.mp ht) z hη
   exact ⟨n0,fun n hn => by have := ka n hn; rw [j0,v1,aN (kL n).1] at this; exact this.le⟩
private lemma cMa {U : ℕ} {p M d W : R} (hp : 0 < p) (hM : 0 < M) (hd : 0 < d) (hW : 0 < W)
 (J0 : ℕ) (nS : Fin U → R) (hn : ∀ u, 0 ≤ nS u) (δH : Fin U → R) (h9 : ∀ u, 0 < δH u) :
 ∃ J₁ : ℕ, J0 ≤ J₁ ∧ M * p * (2 : R) ^ (-(J₁ : ℤ)) < d / W ∧
  ∀ u, (nS u * (2 : R) ^ (-(J₁ : ℤ))) ^ p ≤ δH u := by
 obtain ⟨Ja,zO⟩ := cM8 (v4 hd (u7 hW (u7 hM hp)))
 have Z : ∀ u, ∃ Jb : ℕ, (nS u * (2 : R) ^ (-(Jb : ℤ))) ^ p ≤ δH u := fun u => by
  have hu1 : 0 < nS u + 1 := by linarith [hn u]
  obtain ⟨Jb,zg⟩ := cM8 (v4 (rF (h9 u) (1 / p)) hu1)
  have h1 : nS u * (2 : R) ^ (-(Jb : ℤ)) ≤ (δH u) ^ (1 / p) :=
   (mul_le_mul (by linarith) zg.le (by positivity) hu1.le).trans_eq (H6 _ hu1.ne')
  exact ⟨Jb,(rL (gN (hn u) (by positivity)) h1 hp.le).trans_eq
   (by rw [← rM (h9 u).le,one_div_mul_cancel hp.ne',j9])⟩
 choose Jb zg using Z; set J₁ := max (max J0 Ja) (Finset.univ.sup Jb)
 refine ⟨J₁,(x2 _ _).trans (x2 _ _),?_,fun u => ?_⟩
 · have kF : (2 : R) ^ (-(J₁ : ℤ)) ≤ (2 : R) ^ (-(Ja : ℤ)) :=
    A3 (by norm_num) (neg_le_neg (by exact_mod_cast (x1 J0 Ja).trans (x2 _ _)))
   exact (mul_lt_mul_of_pos_left (kF.trans_lt zO) (u7 hM hp)).trans_eq
    (by have := hM.ne'; have := hp.ne'; have := hW.ne'; field_simp)
 · have kF : (2 : R) ^ (-(J₁ : ℤ)) ≤ (2 : R) ^ (-(Jb u : ℤ)) :=
    A3 (by norm_num) (neg_le_neg (by exact_mod_cast (Gf (mU u)).trans (x1 _ _)))
   exact (rL (gN (hn u) (by positivity)) (gL kF (hn u)) hp.le).trans (zg u)
private lemma cMb {K : Type*} [RK K] {p d M D nT : R} [Fact (1 ≤ p)] (h6 : 1 < p) (hd : 0 < d)
 (hM : 0 < M) (hD : 0 < D) (hn : 0 ≤ nT) (df L : ℕ) (nB : Fin df → R) (hB : ∀ i, 0 ≤ nB i)
 (sl : Fin df → LS K (Measure.count : Measure ℕ) p →L[K] bf K p) :
 ∃ (δm : R) (Jm : ℕ), 0 < δm ∧
  (∀ k, (∑ i, nB i * (bY p δm ((sl i (bl K p k)).1 : R → K)).toReal) < d / (M * D)) ∧
  ((L : R) * (2 * nT * (2 : R) ^ (-(Jm : ℤ))) ^ p ≤ δm / M) ∧
  ((L : R) * M * p * (2 : R) ^ (-(Jm : ℤ)) < d / D) := by
 have hp : 0 < p := z1.trans h6; set Bm : R := 1 + ∑ i, nB i
 have hBm : 0 < Bm := H4 z1 (sG fun i _ => hB i)
 choose δi kt kU using fun i => cb h6 (sl i) (d / (M * D * Bm)) (by positivity)
 set δm : R := (insert (1 : R) (Finset.univ.image δi)).min' (Finset.insert_nonempty _ _)
 have kD : 0 < δm := (Finset.lt_min'_iff _ _).mpr fun x hx => by
  rcases Finset.mem_insert.mp hx with rfl | zy
  · exact z1
  · obtain ⟨i,_,rfl⟩ := mB.mp zy; exact kt i
 have kz : ∀ k, (∑ i, nB i * (bY p δm ((sl i (bl K p k)).1 : R → K)).toReal) < d / (M * D) :=
  fun k =>
  (sL fun i _ => gL ((tM ((bZ p _ _).trans_lt (sl i (bl K p k)).2).ne
   (q1 (A0 (Finset.min'_le _ _ (mN (mE δi (mU i))))))).trans (kU i k).le) (hB i)).trans_lt <|
   (show _ = (∑ i, nB i) / Bm * (d / (M * D)) by
    rw [← sN]; simp only [div_eq_mul_inv,mul_inv]; ring).trans_lt <|
    (E3 ((div_lt_one hBm).mpr (by simp [Bm])) (by positivity)).trans_eq (u1 _)
 have hL1 : (0 : R) < (L : R) + 1 := C6 L; have hML : 0 < M * ((L : R) + 1) := u7 hM hL1
 have hn1 : 0 < 2 * nT + 1 := by linarith
 obtain ⟨J1,k8⟩ := cM8 (v4 (rF (v4 kD hML) (1 / p)) hn1)
 obtain ⟨J2,zA⟩ := cM8 (v4 hd (u7 hD (u7 (u7 (C6 L) hM) hp)))
 set Jm := max J1 J2; refine ⟨δm,Jm,kD,kz,?_,?_⟩
 · have hz : (2 : R) ^ (-(Jm : ℤ)) ≤ (2 : R) ^ (-(J1 : ℤ)) :=
    A3 (by norm_num) (neg_le_neg (by exact_mod_cast x2 J1 J2))
   have h1 : 2 * nT * (2 : R) ^ (-(Jm : ℤ)) ≤ (δm / (M * ((L : R) + 1))) ^ (1 / p) :=
    (mul_le_mul (by linarith) (hz.trans k8.le) (by positivity) hn1.le).trans_eq (H6 _ hn1.ne')
   have h2 : (L : R) ≤ (L : R) + 1 := by linarith
   exact (mul_le_mul h2 ((rL (by positivity) h1 hp.le).trans_eq
    (by rw [← rM (v4 kD hML).le,one_div_mul_cancel hp.ne',j9]))
     (by positivity) hL1.le).trans_eq (by have := hM.ne'; have := hL1.ne'; field_simp)
 · have hz : (2 : R) ^ (-(Jm : ℤ)) ≤ (2 : R) ^ (-(J2 : ℤ)) :=
    A3 (by norm_num) (neg_le_neg (by exact_mod_cast x1 J1 J2))
   have h2 : (L : R) * M * p ≤ ((L : R) + 1) * M * p := gR (gR (by linarith) hM.le) hp.le
   exact (mul_lt_mul' h2 (hz.trans_lt zA) (by positivity) (by positivity)).trans_eq
    (by have := hM.ne'; have := hp.ne'; have := hD.ne'; have := hL1.ne'; field_simp)
private lemma cMc (K : Type*) [RK K] {p c : R} [Fact (1 ≤ p)] (ky : 2 < p) (hc : 0 < c) {U : ℕ}
 (S : Fin U → be K p →L[K] bf K p) (Y : Fin U → R) (hβ : ∀ u, 0 ≤ Y u)
 (hO : ∀ k, c * p / 2 ≤ ∑ u, Y u * ‖S u (bl K p k)‖) : False := by
 have H : 0 < p := by linarith
 have kp : 0 < U := by
  by_contra h0; have zG := Nat.eq_zero_of_not_pos h0; have zQ := hO 0; subst zG
  simp only [Finset.univ_eq_empty,sY] at zQ; linarith [show 0 < c * p / 2 by positivity]
 have zr : ∀ k, ∃ u, c * p / (2 * (U : R)) ≤ Y u * ‖S u (bl K p k)‖ := fun k => by
  by_contra zd; push Not at zd
  have zl : (∑ u, Y u * ‖S u (bl K p k)‖) < ∑ _ : Fin U, c * p / (2 * (U : R)) :=
   Finset.sum_lt_sum_of_nonempty ⟨⟨0,kp⟩,mU _⟩ fun u _ => zd u
  simp only [sK,cU,j6,nM] at zl
  have : (U : R) * (c * p / (2 * (U : R))) = c * p / 2 := by
   have : (U : R) ≠ 0 := Nat.cast_ne_zero.mpr kp.ne'; field_simp
  linarith [hO k]
 choose pick kR using zr; obtain ⟨u₀,kw⟩ := Finite.exists_infinite_fiber pick
 have A : Set.Infinite {k : ℕ | pick k = u₀} := Set.infinite_coe_iff.mp kw
 have zu : 0 < Y u₀ := lt_of_le_of_ne (hβ u₀) fun h => by
  obtain ⟨k0,zC⟩ := A.nonempty; have hk : c * p / (2 * (U : R)) ≤ Y u₀ * ‖S u₀ (bl K p k0)‖ :=
  (pM.mp zC) ▸ kR k0
  rw [← h,zero_mul] at hk; linarith [show 0 < c * p / (2 * (U : R)) by positivity]
 let idx : ℕ → ℕ := fun n => Nat.rec (Classical.choose A.nonempty)
  (fun _ prev => Classical.choose (A.exists_gt prev)) n
 have k9 : StrictMono idx := strictMono_nat_of_lt_succ fun n =>
  (Classical.choose_spec (A.exists_gt (idx n))).2
 have kH : ∀ n, pick (idx n) = u₀ := fun n => by
  cases n with
  | zero => exact pM.mp (Classical.choose_spec A.nonempty)
  | succ k => exact pM.mp (Classical.choose_spec (A.exists_gt (idx k))).1
 let μd : Measure Unit := Measure.dirac ()
 let ι : bf K p →L[K] Lp (bf K p) 1 μd := LinearMap.mkContinuous
  { toFun := fun g => (memLp_const g).toLp (fun _ => g)
    map_add' := fun g1 g2 => by
     rw [lE]; filter_upwards [(memLp_const (g1 + g2)).coeFn_toLp, lB ((memLp_const g1).toLp _)
      ((memLp_const g2).toLp _), (memLp_const g1).coeFn_toLp, (memLp_const g2).coeFn_toLp]
      with _ a b d e; rw [a,b,pA,d,e]
    map_smul' := fun r g => by
     rw [lE]; filter_upwards [(memLp_const (r • g)).coeFn_toLp, lS r ((memLp_const g).toLp _),
      (memLp_const g).coeFn_toLp] with _ a b d; exact a.trans ((b.trans (x8 (r • ·) d)).symm) }
  1 (fun g => by
   dsimp only [LinearMap.coe_mk,AddHom.coe_mk]
   rw [u1,lT,eLpNorm_const' (c := g) one_ne_zero q9]; simp [μd])
 refine cE μd ky (ι.comp (S u₀)) (c₀ := c * p / (2 * (U : R) * Y u₀)) (by positivity) idx k9 ?_
 intro n; have h1 : c * p / (2 * (U : R)) ≤ Y u₀ * ‖S u₀ (bl K p (idx n))‖ := kH n ▸ kR (idx n)
 have hn : ‖(ι.comp (S u₀)) (bl K p (idx n))‖ = ‖S u₀ (bl K p (idx n))‖ := by
  dsimp only [ι,ContinuousLinearMap.comp_apply,LinearMap.mkContinuous_apply,LinearMap.coe_mk,
   AddHom.coe_mk]; rw [lT,eLpNorm_const' (c := S u₀ (bl K p (idx n))) one_ne_zero q9]; simp [μd]
 rw [hn,div_le_iff₀' (by positivity)]
 exact ((div_le_iff₀' (by positivity)).mp h1).trans_eq (by ring)
private lemma cMd {U : ℕ} (f : Fin U → ℤ → ℕ → R) (hf : ∀ u j k, f u j k ∈ Icc (0 : R) 1) :
 ∃ (φ : ℕ → ℕ) (aH : Fin U → ℤ → R), StrictMono φ ∧ (∀ u j, aH u j ∈ Icc (0 : R) 1) ∧
  ∀ u j, Tendsto (fun n => f u j (φ n)) atTop (𝓝 (aH u j)) := by
 let zN : ℕ → ℤ := fun q => if q % 2 = 0 then ((q / 2 : ℕ) : ℤ) else -(((q / 2 : ℕ) + 1 : ℕ) : ℤ)
 let qZ : ℤ → ℕ := fun j => if 0 ≤ j then 2 * j.toNat else 2 * (-j - 1).toNat + 1
 have zi : ∀ j, zN (qZ j) = j := fun j => by
  by_cases hj : 0 ≤ j
  · have h1 : qZ j = 2 * j.toNat := x5 hj; rw [h1]; dsimp only [zN]; rw [x5 (by omega)]; omega
  · have h1 : qZ j = 2 * (-j - 1).toNat + 1 := x6 hj; rw [h1]; dsimp only [zN]
    rw [x6 (by omega)]; omega
 obtain ⟨φ,aR,kv,kj,k7⟩ := cC
  (x := fun i k => if hu : i.unpair.1 < U then f ⟨i.unpair.1,hu⟩ (zN i.unpair.2) k else 0)
  (fun i k => by
   split_ifs with hu
   · exact hf ⟨i.unpair.1,hu⟩ _ k
   · exact ⟨v9,z0⟩)
 refine ⟨φ,fun u j => aR (Nat.pair u.1 (qZ j)),kv,fun _ _ => kj _,fun u j => ?_⟩
 simpa [Nat.unpair_pair,u.2,zi j] using k7 (Nat.pair u.1 (qZ j))
private lemma cMe {ι : Type*} [Finite ι] (f : ι → ℕ → R) (hf : ∀ q n, f q n ∈ Icc (0 : R) 1) :
 ∃ (o : ℕ → ℕ) (a : ι → R), StrictMono o ∧ (∀ q, a q ∈ Icc (0 : R) 1) ∧
  ∀ q, Tendsto (fun n => f q (o n)) atTop (𝓝 (a q)) := by
 cases nonempty_fintype ι; let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
 obtain ⟨o,aR,hD,k3,k1⟩ := cC
  (x := fun i n => if hi : i < Fintype.card ι then f (e ⟨i,hi⟩) n else 0)
  (fun i n => by
   split_ifs with hi
   · exact hf (e ⟨i,hi⟩) n
   · exact ⟨v9,z0⟩)
 refine ⟨o,fun q => aR (e.symm q).1,hD,fun q => k3 (e.symm q).1,fun q => (k1 _).congr fun n => ?_⟩
 rw [x7 (e.symm q).2,show e ⟨(e.symm q).1,(e.symm q).2⟩ = q from e.apply_symm_apply q]
private lemma cMf {N N' : ℕ} {d : R} (g : ℕ → R) (hg : ∀ m, 0 ≤ g m) (hw : Sm g)
 (hN : (∑' m, g (m + N)) < d) (s : ℕ → R) (hs : ∀ m, s m ≤ 4 * g m) :
 (∑ m : {m // m ∈ Finset.Ico N N'}, s m.1) ≤ 4 * d := by
 refine ((sL fun m _ => hs m.1).trans_eq ((B3 (Finset.Ico N N') fun m => 4 * g m).trans
  (sM _ _ _).symm)).trans (gL (le_trans ?_ hN.le) (by norm_num))
 have kK : (Finset.range (N' - N)).image (· + N) = Finset.Ico N N' := by
  ext k; simp only [mB,mF,mJ]
  exact ⟨by rintro ⟨i,_,rfl⟩; omega,fun hk => ⟨k - N,by omega,by omega⟩⟩
 rw [← kK,B6 fun _ _ _ _ h => add_right_cancel h]
 exact (hw.comp_injective (D3 N)).sum_le_tsum _ fun _ _ => hg _
private lemma cMg {N0 N' : ℕ} {e : R} (g : ℕ → R) (hg : ∀ m, 0 ≤ g m) (hw : Sm g) (h : N0 ≤ N')
 (hk : (∑' m, g (m + N0)) < e) : (∑' m, g (m + N')) < e :=
 lX (by
  have h1 := hw.sum_add_tsum_nat_add N0; have h2 := hw.sum_add_tsum_nat_add N'
  have h3 := B7 (Finset.range_mono h) fun m _ _ => hg m; linarith) hk
private lemma cN (K : Type*) [RK K] {p : R} (h6 : 1 < p) (F : ℕ → Type*) [∀ m, NG (F m)]
 [∀ m, NS K (F m)]
 [∀ m, FD K (F m)] :
 haveI : Fact (1 ≤ p) := ⟨h6.le⟩
 ¬ IE K (be K p) (lp (fun m => PT K (bf K p) (F m)) 1) := by
 have zS : Fact (1 ≤ p) := ⟨h6.le⟩; have H : 0 < p := z1.trans h6
 rintro ⟨T,c,hc,km⟩
 obtain ⟨coordMap,hcm,hI,w⟩ : ∃ cm : ∀ m, be K p →L[K] PT K (bf K p) (F m),
  (∀ m x, cm m x = T x m) ∧ (∀ x, ‖T x‖ = ∑' m, ‖cm m x‖) ∧ ∀ x, Sm fun m => ‖cm m x‖ :=
  ⟨fun m => LinearMap.mkContinuous
   { toFun := fun x => T x m
     map_add' := fun _ _ => by simp [map_add]
     map_smul' := fun _ _ => by simp [map_smul] } ‖T‖
    (fun x => (lp.norm_apply_le_norm one_ne_zero (T x) m).trans (T.le_opNorm x)),
   fun _ _ => rfl, fun x => by rw [lW z1]; simp,
   fun x => by simpa using (lp.memℓp (T x)).summable z1⟩
 choose dF slF bF ze using fun m => cG (F m) (coordMap m)
 have h7 : ∀ N : ℕ, ∃ (U : ℕ) (S : Fin U → (be K p →L[K] bf K p)) (Y : Fin U → R), (∀ u, 0 ≤ Y u) ∧
  ∀ x, (∑ m ∈ Finset.range N, ‖coordMap m x‖) ≤ ∑ u : Fin U, Y u * ‖S u x‖ := by
  intro N; let Idx := Σ m : Fin N, Fin (dF m.1)
  set U := Fintype.card Idx; let e : Fin U ≃ Idx := (Fintype.equivFin Idx).symm
  refine ⟨U, fun u => slF (e u).1.1 (e u).2, fun u => ‖bF (e u).1.1 (e u).2‖, fun _ => nN _,
   fun x => ?_⟩
  calc (∑ m ∈ Finset.range N, ‖coordMap m x‖)
    = ∑ m : Fin N, ‖coordMap m.1 x‖ := (Fin.sum_univ_eq_sum_range _ N).symm
    _ ≤ ∑ m : Fin N, ∑ i : Fin (dF m.1), ‖bF m.1 i‖ * ‖slF m.1 i x‖ := sL fun m _ => by
         rw [ze m.1 x]; exact (nS _ _).trans (sL fun i _ => by
          rw [PT.nt,u5])
    _ = ∑ q : Idx, ‖bF q.1.1 q.2‖ * ‖slF q.1.1 q.2 x‖ := (Fintype.sum_sigma (f := fun q : Idx =>
        ‖bF q.1.1 q.2‖ * ‖slF q.1.1 q.2 x‖)).symm
    _ = _ := (e.sum_comp fun q => ‖bF q.1.1 q.2‖ * ‖slF q.1.1 q.2 x‖).symm
 rcases lt_or_ge 2 p with ky | ky
 · obtain ⟨N,hN⟩ := bC h6 T (c * p / 2) (by positivity)
   obtain ⟨U,S,Y,hβ,O⟩ := h7 N
   have hO : ∀ k : ℕ, c * p / 2 ≤ ∑ u : Fin U, Y u * ‖S u (bl K p k)‖ := fun k => by
    have h1 : c * p ≤ ‖T (bl K p k)‖ := by simpa [bn K p k] using km (bl K p k)
    have h2 := (w (bl K p k)).sum_add_tsum_nat_add N; rw [← hI] at h2
    have h3 := hN k; have h4 := O (bl K p k)
    simp_rw [← hcm] at h3; linarith
   exact cMc K ky hc S Y hβ hO
 set Kp : R := ck p; have G : 0 < Kp := cn h6
 set d : R := c / (32 * Kp + 10); have v : 0 < d := by positivity
 obtain ⟨N,hN⟩ := bC h6 T d v; obtain ⟨U,S,Y,hβ,O⟩ := h7 N
 set W : R := 1 + ∑ u : Fin U, Y u; have X : 0 < W := lY z1 (A6 (sG fun u _ => hβ u))
 choose gH zk kn using fun (u : Fin U) (k : ℕ) =>
  (⟨_,(S u (bl K p k)).1.aemeasurable.measurable_mk,(S u (bl K p k)).1.aemeasurable.ae_eq_mk⟩ :
   ∃ g : R → K, Mb g ∧ ((S u (bl K p k)).1 : R → K) =ᵐ[uI] g)
 obtain ⟨φ,aH,kv,P,hh⟩ := cMd (fun u j k => ce j (gH u k)) (fun _ _ _ => cf _ _)
 have k2 : ∀ (u : Fin U) (F' : Finset ℤ),
  ∑ j ∈ F', (2 : R) ^ j * (aH u j) ^ (1 / p) ≤ 2 * ‖S u‖ := fun u F' => by
  have ht : Tendsto (fun n => ∑ j ∈ F', (2 : R) ^ j * (ce j (gH u (φ n))) ^ (1 / p))
   atTop (𝓝 (∑ j ∈ F', (2 : R) ^ j * (aH u j) ^ (1 / p))) :=
   B2 F' fun j _ => ((hh u j).rpow_const (Or.inr (oD.mpr H).le)).const_mul _
  refine le_of_tendsto ht (j8 fun n => ?_)
  have z3 : ∀ j, ce j (gH u (φ n)) = ce j ((S u (bl K p (φ n))).1 : R → K) := fun j => by
   dsimp only [ce]; congr 1; exact q5 ((kn u (φ n)).symm.mono fun t ht => propext
    ⟨fun ⟨h1,h2⟩ => ⟨ht ▸ h1,ht ▸ h2⟩, fun ⟨h1,h2⟩ => ⟨ht.symm ▸ h1,ht.symm ▸ h2⟩⟩)
  simp_rw [z3]
  calc _ ≤ (2 / p) * ‖S u (bl K p (φ n))‖ := cg _ F'
    _ ≤ (2 / p) * (‖S u‖ * p) := gL
        (by simpa [bn K p] using (S u).le_opNorm (bl K p (φ n))) (by positivity)
    _ = 2 * ‖S u‖ := by field_simp
 obtain ⟨J0,ku⟩ := cM6 (p := p) (v4 v X) aH (fun u => 2 * ‖S u‖) (fun u j => (P u j).1) k2
 choose ψM kS kb kN using fun (u : Fin U) (j : ℤ) => cM7 K h6 ky (aH u j) j
 have k6 : Tendsto (fun M : ℕ =>
  (∑ u : Fin U, Y u * ∑ j ∈ Finset.Ico (-(J0 : ℤ)) (J0 : ℤ), ψM u j M) / cj p M)
  atTop (𝓝 0) := by
  simpa [Finset.sum_div,mul_div_assoc] using B2 Finset.univ fun u _ =>
   (B2 (Finset.Ico (-(J0 : ℤ)) (J0 : ℤ)) fun j _ => kb u j).const_mul (Y u)
 obtain ⟨M0,zI⟩ := (tP.mp k6) d v; set M : ℕ := max M0 1
 have kP : 1 ≤ M := x1 M0 1; have zx : (0 : R) < M := cP.mpr kP; have V : 1 ≤ cj p M := cm h6.le kP
 have kC : (∑ u : Fin U, Y u * ∑ j ∈ Finset.Ico (-(J0 : ℤ)) (J0 : ℤ), ψM u j M) < d * cj p M := by
  have h := zI M (x2 M0 1); rw [j0,v1] at h
  exact (div_lt_iff₀ (z1.trans_le V)).mp ((le_abs_self _).trans_lt h)
 obtain ⟨N'raw,kY⟩ := bC h6 T (d / (M : R)) (by positivity)
 set N' : ℕ := max N N'raw
 have kB : ∀ k, (∑' m, ‖coordMap (m + N') (bl K p k)‖) < d / (M : R) := fun k =>
  cMg (fun m => ‖coordMap m (bl K p k)‖) (fun _ => nN _) (w _) (x1 N N'raw)
   (by simpa only [hcm] using kY k)
 choose δH h9 ko using fun u : Fin U => cb h6 (S u) (d / ((M : R) * W)) (by positivity)
 obtain ⟨J₁,zc,z8,z7⟩ := cMa H zx v X J0 (fun u => ‖S u‖) (fun u => nN _) δH h9
 set kV : R := 1 + ∑ j ∈ Finset.Ico (-(J₁ : ℤ)) (J₁ : ℤ), (2 : R) ^ (j + 1)
 set ηH : R := (d / (W * Kp * kV)) ^ p; have hG : 0 < ηH := by positivity
 have kh : ∃ nHead : ℕ, ∀ n ≥ nHead, ∀ (u : Fin U) (j : ℤ), j ∈ Finset.Ico (-(J₁ : ℤ)) (J₁ : ℤ) →
  ce j (gH u (φ n)) ≤ if 0 < aH u j then min 1 (2 * aH u j) else ηH := by
  have h1 : ∀ q : Fin U × {j : ℤ // j ∈ Finset.Ico (-(J₁ : ℤ)) (J₁ : ℤ)}, ∃ nq : ℕ, ∀ n ≥ nq,
   ce q.2.1 (gH q.1 (φ n)) ≤ if 0 < aH q.1 q.2.1 then min 1 (2 * aH q.1 q.2.1) else ηH := fun q =>
   cM9 (fun _ => cf _ _) (hh q.1 q.2.1) hG
  choose nq zh using h1
  exact ⟨Finset.univ.sup nq, fun n hn u j hj => zh (u, ⟨j,hj⟩) n
   ((Gf (mU (u, ⟨j,hj⟩))).trans hn)⟩
 obtain ⟨nHead,hW⟩ := kh; choose Lm ym kG ke using fun m : ℕ => bd K (bf K p) (F m)
 choose fm kX k4 using fun (m k : ℕ) => ke m (coordMap m (bl K p k))
 choose gM zm kl using fun (m k : ℕ) (l : Fin (Lm m)) =>
  (⟨_,(fm m k l).1.aemeasurable.measurable_mk,(fm m k l).1.aemeasurable.ae_eq_mk⟩ :
   ∃ g : R → K, Mb g ∧ ((fm m k l).1 : R → K) =ᵐ[uI] g)
 set D : R := ((N' - N : ℕ) : R) + 1; have h8 : 0 < D := by positivity
 choose δM JM zp kx zb z6 using fun m =>
  cMb h6 v zx h8 (nN T) (dF m) (Lm m) (fun i => ‖bF m i‖) (fun _ => nN _) (slF m)
 let MidIdx := Σ (m : {m : ℕ // m ∈ Finset.Ico N N'}) (_ : Fin (Lm m.1)),
  {j : ℤ // j ∈ Finset.Ico (-(JM m.1 : ℤ)) (JM m.1 : ℤ)}
 obtain ⟨o,aMr,hD,k3,k1⟩ := cMe (ι := MidIdx) (fun q n => ce q.2.2.1 (gM q.1.1 (φ n) q.2.1))
  (fun _ _ => cf _ _)
 let ψ : ℕ → ℕ := fun n => φ (o n); have kr : StrictMono ψ := kv.comp hD
 let aM : ∀ (m : {m // m ∈ Finset.Ico N N'}) (_ : Fin (Lm m.1)),
  {j : ℤ // j ∈ Finset.Ico (-(JM m.1 : ℤ)) (JM m.1 : ℤ)} → R := fun m l j => aMr ⟨m,l,j⟩
 have ho : ∀ m l j, Tendsto (fun n => ce j.1 (gM m.1 (ψ n) l)) atTop (𝓝 (aM m l j)) :=
  fun m l j => k1 ⟨m,l,j⟩
 have kf : (∑ m : {m // m ∈ Finset.Ico N N'}, ∑ l : Fin (Lm m.1), ∑ j :
  {j : ℤ // j ∈ Finset.Ico (-(JM m.1 : ℤ)) (JM m.1 : ℤ)},
   (2 : R) ^ j.1 * (aM m l j) ^ (1 / p)) ≤ 4 * d := by
  refine le_of_tendsto (B2 Finset.univ fun m _ => B2 Finset.univ
   fun l _ => B2 Finset.univ fun j _ => ((ho m l j).rpow_const (Or.inr (oD.mpr H).le)).const_mul _)
   (j8 fun n => ?_)
  have Z : ∀ (m : {m // m ∈ Finset.Ico N N'}) (l : Fin (Lm m.1)),
   (∑ j : {j : ℤ // j ∈ Finset.Ico (-(JM m.1 : ℤ)) (JM m.1 : ℤ)}, (2 : R) ^ j.1 *
    (ce j.1 (gM m.1 (ψ n) l)) ^ (1 / p)) ≤
   2 * ‖fm m.1 (ψ n) l‖ := fun m l => by
   rw [B3 (Finset.Ico (-(JM m.1 : ℤ)) (JM m.1 : ℤ))
    (fun j => (2 : R) ^ j * (ce j (gM m.1 (ψ n) l)) ^ (1 / p))]
   have z3 : ∀ j, ce j (gM m.1 (ψ n) l) = ce j ((fm m.1 (ψ n) l).1 : R → K) := fun j => by
    dsimp only [ce]; congr 1; exact q5 ((kl m.1 (ψ n) l).symm.mono fun t ht => propext
     ⟨fun ⟨h1,h2⟩ => ⟨ht ▸ h1,ht ▸ h2⟩, fun ⟨h1,h2⟩ => ⟨ht.symm ▸ h1,ht.symm ▸ h2⟩⟩)
   simp_rw [z3]; exact (cg (fm m.1 (ψ n) l) _).trans
    (gR ((div_le_self z2 h6.le)) (nN _))
  exact (sL fun m _ => sL fun l _ => Z m l).trans (cMf (fun m => ‖coordMap m (bl K p (ψ n))‖)
   (fun _ => nN _) (w _) (by simpa only [hcm] using hN (ψ n)) (fun m => ∑ l, 2 * ‖fm m (ψ n) l‖)
   fun m => by rw [← sM]; linarith [k4 m (ψ n)])
 let ηM : ℕ → R := fun m => (d / (D * ((Lm m : R) + 1) * Kp *
   (1 + ∑ j ∈ Finset.Ico (-(JM m : ℤ)) (JM m : ℤ), (2 : R) ^ (j + 1)))) ^ p
 have kq : ∃ nMid : ℕ, nHead ≤ nMid ∧ ∀ n ≥ nMid, ∀ q : MidIdx, ce q.2.2.1 (gM q.1.1 (ψ n) q.2.1) ≤
   if 0 < aM q.1 q.2.1 q.2.2 then min 1 (2 * aM q.1 q.2.1 q.2.2) else ηM q.1.1 := by
  choose nq zh using fun q : MidIdx => cM9 (fun _ => cf _ _) (ho q.1 q.2.1 q.2.2)
    (rF (v4 v (u7 (u7 (u7 h8 (C6 _)) G) (H4 z1
      (sG fun _ _ => (A5 (C8 R) _).le)))) p)
  exact ⟨max nHead (Finset.univ.sup nq), x2 _ _, fun n hn q => zh q n
   ((Gf (mU q)).trans ((x1 _ _).trans hn))⟩
 obtain ⟨nMid,zv,kc⟩ := kq; let idx : Fin M → ℕ := fun r => ψ (nMid + r.1)
 have kA : Function.Injective idx := fun r1 r2 h => Fin.ext (Nat.add_left_cancel (kr.injective h))
 let x : (Fin M → Bool) → be K p := fun s => ∑ r : Fin M, ((ci p r : K) * bD K (s r)) • bl K p
  (idx r)
 have ks : c * cj p M ≤ bG (fun s => ‖T (x s)‖) := by
  refine (bI M (c * cj p M)).symm.trans_le (bL fun s => ?_)
  exact (gL ((co K ky idx kA s).trans_eq (x8 norm (sC rfl fun r _ => smul_smul _ _ _))) hc.le).trans
   (km (x s))
 have kg : ∀ s, ‖T (x s)‖ = (∑ m ∈ Finset.range N, ‖coordMap m (x s)‖) +
  (∑ m ∈ Finset.Ico N N', ‖coordMap m (x s)‖) +
  (∑' m, ‖coordMap (m + N') (x s)‖) := fun s => by
  rw [hI,← (w (x s)).sum_add_tsum_nat_add N',← B9 _ (x2 N N'raw)]
 have z4 : bG (fun s => ∑' m, ‖coordMap (m + N') (x s)‖) ≤ d * cj p M :=
  (bL fun s => cM2 v.le zx V coordMap w idx (fun r => (kB (idx r)).le) s).trans_eq (bI _ _)
 have za : bG (fun s => ∑ m ∈ Finset.range N, ‖coordMap m (x s)‖) ≤ (8 * Kp + 4) * d * cj p M := by
  have hY : ∀ u : Fin U, bG (fun s => ‖S u (x s)‖) ≤
   (∑ j ∈ Finset.Ico (-(J0 : ℤ)) (J0 : ℤ), ψM u j M) + ((4 * Kp + 3) * (d / W)) * cj p M := fun u =>
   cK h6 ky (S u) kP zc v X hG (ko u) (z7 u) z8 (v0 (cM3 H v X G J₁))
    (aH u) (P u) (ku u J₁ zc) (ψM u) (fun j => kS u j M)
    (fun j _ ha h hm E kJ ki kM => kN u j ha kP h hm E kJ ki kM)
    idx (fun r => gH u (idx r)) (fun r => zk u (idx r)) (fun r => kn u (idx r))
    (fun r j hj => hW (o (nMid + r.1)) (zv.trans ((Nat.le_add_right _ _).trans (hD.id_le _))) u j
     hj)
  exact cM4 v X G V Y hβ (by simp [W]) (fun u s => ‖S u (x s)‖) _ (fun s => O (x s)) _ kC.le hY
 have kZ : bG (fun s => ∑ m ∈ Finset.Ico N N', ‖coordMap m (x s)‖) ≤
  (16 * Kp + 3) * d * cj p M := by
  rw [bK,← B3 (Finset.Ico N N')]; have kW : ∀ m : {m // m ∈ Finset.Ico N N'}, bG
   (fun s => ‖coordMap m.1 (x s)‖) ≤ (3 * (d / D) + 4 * Kp * ∑ l : Fin (Lm m.1), ∑ j :
     {j : ℤ // j ∈ Finset.Ico (-(JM m.1 : ℤ)) (JM m.1 : ℤ)},
      (2 : R) ^ j.1 * (aM m l j) ^ (1 / p)) * cj p M := fun m =>
   have : CS (F m.1) := FiniteDimensional.complete K (F m.1); cM h6 ky (coordMap m.1) kP v h8 (nN T)
    (rF (v4 v (u7 (u7 (u7 h8 (C6 _)) G) (H4 z1
      (sG fun _ _ => (A5 (C8 R) _).le)))) p)
    (bF m.1) (slF m.1) (ze m.1) (kx m.1)
    (ym m.1) (kG m.1) idx (fun r => fm m.1 (idx r)) (fun r => kX m.1 (idx r))
    (fun r l => by
     have h1 : ‖fm m.1 (idx r) l‖ ≤ ∑ l', ‖fm m.1 (idx r) l'‖ := sO (fun _ _ => nN _) (mU l)
     have h2 : ‖coordMap m.1 (bl K p (idx r))‖ ≤ ‖T‖ * p :=
      (hcm m.1 _ ▸ (lp.norm_apply_le_norm one_ne_zero (T _) m.1).trans
       (T.le_opNorm _)).trans_eq (by rw [bn K p])
     linarith [k4 m.1 (idx r)])
    (fun r => gM m.1 (idx r)) (fun r => zm m.1 (idx r)) (fun r => kl m.1 (idx r))
    (zb m.1) (z6 m.1) rfl (aM m)
    (fun l j => (k3 ⟨m,l,j⟩).1)
    (fun r l j => kc (nMid + r.1) (Nat.le_add_right _ _) ⟨m,l,j⟩)
  refine (sL fun m _ => kW m).trans ?_
  rw [← sN,sA]; refine gR ?_ (z0.trans V)
  have zo : (∑ _ : {m // m ∈ Finset.Ico N N'}, 3 * (d / D)) ≤ 3 * d := by
   simp only [sK,cU,Gk,Nat.card_Ico,nM]
   exact (show ((N' - N : ℕ) : R) * (3 * (d / D)) = (((N' - N : ℕ) : R) / D) * (3 * d) by
    ring).trans_le ((gR ((v5 h8).mpr (A6 z0)) (gN (by norm_num) v.le)).trans_eq (u1 _))
  have h4 := gL kf (gN (by norm_num : (0 : R) ≤ 4) G.le); rw [sM] at h4
  linarith [u9 zo h4]
 exact cM5 hc G V rfl ks (by rw [x8 bG (funext kg),bJ,bJ]; exact u9 (u9 za kZ) z4)

/-- Stabilization-class nonembedding `ℓ_{p,1}(𝕜) ⊗̂_π Y ↪̸ L_{p,1}(0,1) ⊗̂_π X` (`1 < p`). -/
theorem stabilizationClass_nonembedding.{u} (𝕜 : Type u) [RCLike 𝕜] {p : ℝ} (hp : 1 < p)
 (A B X Y P Q : Type u)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
 [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
 [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
 [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
 [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [CompleteSpace Q]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A)
 (hB : IsLorentzSpace 𝕜 (volume.restrict (Ioo (0 : ℝ) 1)) p 1 B)
 (hX : IsInStabilizationClass 𝕜 X) [Nontrivial Y]
 (hP : IsProjectiveTensor 𝕜 A Y P) (hQ : IsProjectiveTensor 𝕜 B X Q) :
 ¬ IsomorphicallyEmbeds 𝕜 P Q := by
 have d : Fact (1 ≤ p) := ⟨hp.le⟩; obtain ⟨F,iN,iS,iFD,a⟩ := hX
 intro c; have eA : be 𝕜 p ≃L[𝕜] A := (aC 𝕜 Measure.count p A hA).symm
 have eB : B ≃L[𝕜] bf 𝕜 p := aC 𝕜 uI p B hB; have eP : PT 𝕜 A Y ≃ₗᵢ[𝕜] P := aY PT.ip hP
 have eQ : Q ≃ₗᵢ[𝕜] PT 𝕜 B X := aY hQ PT.ip; have eBX : IC 𝕜 (PT 𝕜 B X) (PT 𝕜 (bf 𝕜 p) (lp F 1)) :=
  IC.pt ⟨eB.toContinuousLinearMap,eB.symm.toContinuousLinearMap,eB.symm_apply_apply⟩ a
 have eLp := a0 𝕜 (bf 𝕜 p) F; have b : IE 𝕜 (be 𝕜 p) (lp (fun m => PT 𝕜 (bf 𝕜 p) (F m)) 1) :=
  (IE.oe eA).trans <| (aZ 𝕜 A Y).isomorphicallyEmbeds.trans <|
    (IE.oe eP.toContinuousLinearEquiv).trans <| c.trans <| (IE.oe eQ.toContinuousLinearEquiv).trans
     <| eBX.isomorphicallyEmbeds.trans (IE.oe eLp.toContinuousLinearEquiv)
 exact cN 𝕜 hp F b

/-- Resolution of the `q = 1` threshold for `ℓ₁`-FDD projective tensor factors (`1 < p`). -/
theorem arxiv_2611_27153 (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (hp : 1 < p) (A B X Y P Q : Type)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
 [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
 [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
 [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
 [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [CompleteSpace Q]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A)
 (hB : IsLorentzSpace 𝕜 (volume.restrict (Ioo (0 : ℝ) 1)) p 1 B)
 (hX : IsL1FDD 𝕜 X) [Nontrivial Y]
 (hP : IsProjectiveTensor 𝕜 A Y P) (hQ : IsProjectiveTensor 𝕜 B X Q) :
 ¬ IsomorphicallyEmbeds 𝕜 P Q := by
 refine stabilizationClass_nonembedding 𝕜 hp A B X Y P Q hA hB ?_ hP hQ
 obtain ⟨F, iN, iS, iFD, _, ⟨e⟩⟩ := hX
 exact ⟨F,iN,iS,iFD,e.toContinuousLinearMap,e.symm.toContinuousLinearMap,e.symm_apply_apply⟩
private lemma cO (K : Type*) [RK K] {p : R} (hp : 1 < p) : haveI : Fact (1 ≤ p) := ⟨hp.le⟩
 ¬ IE K (be K p) (bf K p) := by
 have b : Fact (1 ≤ p) := ⟨hp.le⟩; intro a
 let F : ℕ → Type _ := fun _ => K; let J : bf K p →L[K] lp (fun m => PT K (bf K p) (F m)) 1 :=
  LinearMap.mkContinuous
   { toFun := fun g => lp.single 1 0 (PT.tm g (1 : K))
     map_add' := fun g1 g2 => by ext k; by_cases h : k = 0 <;> simp [lp.single_apply,h,map_add]
     map_smul' := fun c g => by ext k; by_cases h : k = 0 <;> simp [lp.single_apply,h,map_smul] }
   1 (fun g => by simp [lp.norm_single zero_lt_one,PT.nt])
 refine cN K hp F (a.trans ⟨J,1,z1,fun g => ?_⟩)
 simp [J,lp.norm_single zero_lt_one,PT.nt]

/-- Base endpoint Lorentz nonembedding `ℓ_{p,1}(𝕜) ↪̸ L_{p,1}(0,1; 𝕜)` for all `1 < p`. -/
theorem base_lorentz_nonembedding (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 < p) (A B : Type*)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A)
 (hB : IsLorentzSpace 𝕜 unitIntervalMeasure p 1 B) :
 ¬ IsomorphicallyEmbeds 𝕜 A B := fun h => by
 have : Fact (1 ≤ p) := ⟨hp.le⟩; exact cO 𝕜 hp <|
  (IE.oe (aC 𝕜 Measure.count p A hA).symm).trans <| h.trans (IE.oe (aC 𝕜 uI p B hB))
private lemma cQ (K : Type*) [RK K] {p : R} (hp : 1 < p) (F : ℕ → Type*)
 [∀ n, NG (F n)] [∀ n, NS K (F n)] [∀ n, CS (F n)]
 (hF : ∀ n, IL K (Measure.count : Measure (Fin (n + 1))) p 1 (F n)) :
 haveI : Fact (1 ≤ p) := ⟨hp.le⟩; ¬ IE K (be K p) (lp F 1) := by
 have o : Fact (1 ≤ p) := ⟨hp.le⟩; have m : ∀ n : ℕ, FD K
  (LS K (Measure.count : Measure (Fin (n + 1))) p) := fun n => by
  let q : (Fin (n + 1) → K) →ₗ[K] LS K (Measure.count : Measure (Fin (n + 1))) p :=
   { toFun := fun f => ⟨AEEqFun.mk f mD.aestronglyMeasurable, by
      rw [ak p 1 (aK _ _)]; set B := (Finset.univ.image fun i => ‖f i‖).max' (by simp)
      refine lX (al (g := fun _ => B) p (aA _ fun i => (Finset.le_max' _ _ (mE _ (mU i))).trans
        (le_abs_self B))) ?_
      have hc := ap (Measure.count : Measure (Fin (n + 1))) p B
       ((univ : Set (Fin (n + 1))).indicator fun _ => (1 : R))
      have h1 := as (Measure.count : Measure (Fin (n + 1))) (z1.trans hp) (univ : Set (Fin (n + 1)))
       (1 : R)
      have l : (B • (univ : Set (Fin (n + 1))).indicator fun _ => (1 : R)) = fun _ => B := by
       ext i; simp
      rw [← l,hc,h1]; exact eL G2
       (eL (eL G0 (by simp))
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)))⟩
     map_add' := fun f g => LS.ext (AEEqFun.ext <| by
      filter_upwards [aK (f + g) mD.aestronglyMeasurable, aB (AEEqFun.mk f mD.aestronglyMeasurable)
        (AEEqFun.mk g mD.aestronglyMeasurable),
       aK f mD.aestronglyMeasurable,
       aK g mD.aestronglyMeasurable] with i a b c d
      exact a.trans (b.trans (congrArg₂ (· + ·) c d)).symm)
     map_smul' := fun r f => LS.ext (AEEqFun.ext <| by
      dsimp [RingHom.id_apply]; filter_upwards [aK (r • f) mD.aestronglyMeasurable, aS r
       (AEEqFun.mk f mD.aestronglyMeasurable),
       aK f mD.aestronglyMeasurable] with i a b c
      exact a.trans (b.trans (x8 (r • ·) c)).symm) }
  refine LinearMap.finiteDimensional_of_surjective q (LinearMap.range_eq_top.mpr fun g =>
   ⟨(g.1 : Fin (n + 1) → K),LS.ext (AEEqFun.ext (aK _ _))⟩)
 have : ∀ n, FD K (F n) := fun n =>
  letI := m n
  (aC K (Measure.count : Measure (Fin (n + 1))) p (F n) (hF n)).symm.toLinearEquiv.finiteDimensional
 intro j
 have e : eN uI p 1 (fun _ : R => (1 : K)) = ENNReal.ofReal p := by
  have h1 := as uI (z1.trans hp) (univ : Set R) (1 : K)
  simpa [indicator_univ,unitIntervalMeasure,Real.volume_Ioo] using h1
 have k : eN uI p 1 (fun _ : R => (1 : K)) < ⊤ := by rw [e]; exact G0
 let g0 : bf K p := ⟨AEEqFun.mk (fun _ => (1 : K)) G8, by
  rwa [ak p 1 (aK _ _)]⟩
 have h : ‖g0‖ = p := by rw [LS.nd,ak p 1 (aK _ _),e,tO (z1.trans hp).le]
 let J : lp F 1 →L[K] lp (fun n => PT K (bf K p) (F n)) 1 := LinearMap.mkContinuous
   { toFun := fun w => ⟨fun n => PT.tm g0 (w n), by
      change Memℓp _ 1; rw [memℓp_gen_iff z1]; simpa [PT.nt,h] using
       ((by simpa using (lp.memℓp w).summable z1 : Sm fun n => ‖w
            n‖)).mul_left p⟩
     map_add' := fun _ _ => lp.ext (funext fun _ => map_add _ _ _)
     map_smul' := fun r w => lp.ext (funext fun n => map_smul (PT.tm g0) r (w n)) }
   p (fun w => by
    dsimp; rw [lW z1,lW z1]
    simp [PT.nt,h,tsum_mul_left])
 refine cN K hp F
  (j.trans ⟨J,p,z1.trans hp,fun w => v0 ?_⟩)
 change p * ‖w‖ = ‖(⟨fun n => PT.tm g0 (w n),_⟩ : lp _ 1)‖; rw [lW z1,lW z1]
 simp [PT.nt,h,tsum_mul_left]

/-- Nonembedding of `ℓ_{p,1}(𝕜)` into `(⨁_n ℓ_{p,1}^{n+1}(𝕜))_{ℓ₁}` for all `1 < p`. -/
theorem finiteBlock_l1Sum_nonembedding (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 < p) (A : Type*)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 (F : ℕ → Type*) [∀ n, NormedAddCommGroup (F n)] [∀ n, NormedSpace 𝕜 (F n)]
 [∀ n, CompleteSpace (F n)]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A)
 (hF : ∀ n, IsLorentzSpace 𝕜 (Measure.count : Measure (Fin (n + 1))) p 1 (F n)) :
 ¬ IsomorphicallyEmbeds 𝕜 A (lp F 1) := fun h =>
 haveI : Fact (1 ≤ p) := ⟨hp.le⟩
 cQ 𝕜 hp F hF ((IE.oe (aC 𝕜 Measure.count p A hA).symm).trans h)

/-- Unconditional nonembedding `ℓ_{p,1} ⊗̂_π Y ↪̸ L_{p,1}(0,1) ⊗̂_π L₁(μ)` for `2 < p`. -/
theorem scalar_L1_nonembedding_superquadratic.{u} {Ω : Type u} [MeasurableSpace Ω] (𝕜 : Type u)
 [RCLike 𝕜] (μ : Measure Ω) {p : ℝ} (hp : 2 < p)
 (A B Y P Q : Type u)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
 [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
 [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
 [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [CompleteSpace Q]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A)
 (hB : IsLorentzSpace 𝕜 (volume.restrict (Ioo (0 : ℝ) 1)) p 1 B)
 [Nontrivial Y]
 (hP : IsProjectiveTensor 𝕜 A Y P) (hQ : IsProjectiveTensor 𝕜 B (Lp 𝕜 1 μ) Q) :
 ¬ IsomorphicallyEmbeds 𝕜 P Q := by
 have d : Fact (1 ≤ p) := ⟨by linarith⟩
 intro a; have eA : be 𝕜 p ≃L[𝕜] A := (aC 𝕜 Measure.count p A hA).symm
 have eB : B ≃L[𝕜] bf 𝕜 p := aC 𝕜 uI p B hB; have eP := aY PT.ip hP
 have eQ := aY hQ PT.ip; have b : IC 𝕜 (PT 𝕜 B (Lp 𝕜 1 μ)) (PT 𝕜 (bf 𝕜 p) (Lp 𝕜 1 μ)) := IC.pt
  ⟨eB.toContinuousLinearMap,eB.symm.toContinuousLinearMap,eB.symm_apply_apply⟩
   ⟨ContinuousLinearMap.id 𝕜 _,ContinuousLinearMap.id 𝕜 _,fun _ => rfl⟩
 have eBoch := bb 𝕜 μ (bf 𝕜 p); obtain ⟨S,c,hc,hS⟩ := (IE.oe eA).trans <|
  (aZ 𝕜 A Y).isomorphicallyEmbeds.trans <| (IE.oe eP.toContinuousLinearEquiv).trans <| a.trans <|
    (IE.oe eQ.toContinuousLinearEquiv).trans <| b.isomorphicallyEmbeds.trans
      (IE.oe eBoch.toContinuousLinearEquiv)
 exact cE μ hp S (c₀ := c * p)
  (u7 hc (by linarith)) id strictMono_id fun n => by simpa [bn 𝕜 p n] using hS (bl 𝕜 p n)
end MainNonembeddings
section SharpnessAndDichotomy
private def cR (n : ℕ) : Set R := Ioo ((2 : R) ^ (-((n : ℤ) + 1))) ((2 : R) ^ (-(n : ℤ)))
private lemma cV (n : ℕ) : cR n ⊆ Ioo (0 : R) 1 := fun _ ht => ⟨(A5 (C8 R) _).trans ht.1,
  ht.2.trans_le (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))⟩
private lemma cW : Pairwise fun m n => Disjoint (cR m) (cR n) := fun m n hne => by
 rcases lt_or_gt_of_ne hne with hlt | hgt
 · exact dL.mpr fun _ h1 h2 => E4.mpr
    (A3 (by norm_num : (1 : R) ≤ 2)
     (show -(n : ℤ) ≤ -((m : ℤ) + 1) by omega)) (lt_trans h1.1 h2.2)
 · exact dL.mpr fun _ h1 h2 => E4.mpr
    (A3 (by norm_num : (1 : R) ≤ 2)
     (show -(m : ℤ) ≤ -((n : ℤ) + 1) by omega)) (lt_trans h2.1 h1.2)
private lemma cX (n : ℕ) : uI (cR n) = ofReal ((2 : R) ^ (-((n : ℤ) + 1))) := by
 have a : MT (cR n) := mO; rw [uI,unitIntervalMeasure,rS a,A8 (cV n),cR,vO]
 congr 1; have : (2 : R) ^ (-(n : ℤ)) = 2 * (2 : R) ^ (-((n : ℤ) + 1)) := by
  rw [show -(n : ℤ) = -((n : ℤ) + 1) + 1 by ring,zpow_add_one₀ (by norm_num),u5]
 linarith
private lemma cY (Q : Type*) [RK Q] {p : ℝ} (hp : 1 ≤ p) : haveI : Fact (1 ≤ p) := ⟨hp⟩
 IE Q (lp (fun _ : ℕ => Q) 1) (be Q p) := by
 have : Fact (1 ≤ p) := ⟨hp⟩; have f : 0 < p := z1.trans_le hp
 set R : ℕ := 4 ^ Nat.ceil p; have U : 0 < R := by positivity
 have Z : (4 : ℝ) ≤ (R : ℝ) ^ (1 / p) := by
  have H : 1 ≤ (Nat.ceil p : ℝ) / p := (one_le_div f).mpr (Nat.le_ceil p)
  calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (j9 4).symm
    _ ≤ (4 : ℝ) ^ ((Nat.ceil p : ℝ) / p) := rE (by norm_num) H
    _ = (R : ℝ) ^ (1 / p) := by
        dsimp [R]; push_cast; rw [← rC,← rM (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1; ring
 let u : ℕ → be Q p := fun j => ((((R : ℝ) ^ j) ^ (-(1 / p)) : ℝ) : Q) • ∑ i ∈ Finset.range (R ^ j),
   bl Q p (Nat.pair j i)
 have l : ∀ j, ‖u j‖ = p := fun j => by
  have P : (0 : ℝ) < (R : ℝ) ^ j := by positivity
  have o : Function.Injective (Nat.pair j) := fun _ _ h => (E6.mp h).2
  rw [show u j = ((((R : ℝ) ^ j) ^ (-(1 / p)) : ℝ) : Q) •
   ∑ k ∈ (Finset.range (R ^ j)).image (Nat.pair j), (1 : Q) • bl Q p k by
   dsimp [u]; rw [B6 fun _ _ _ _ h => o h]; simp,
   y3, rO, aP (rF P _),
   bq Q p _ _ (fun _ _ => norm_one), cJ _ o,
   B0, Go R j, u5 p, ← u4,
   ← rA P,
   neg_add_cancel, Real.rpow_zero, u1]
 have g : ∀ c : lp (fun _ : ℕ => Q) 1, Sm fun j => ‖c j • u j‖ := fun c => by
  simpa [norm_smul,l,mul_comm _ p] using
   ((by simpa using (lp.memℓp c).summable z1 : Sm fun j => ‖c j‖)).mul_left p
 let J : lp (fun _ : ℕ => Q) 1 →L[Q] be Q p := LinearMap.mkContinuous
   { toFun := fun c => ∑' j, c j • u j
     map_add' := fun c₁ c₂ => by
      simp_rw [lp.coeFn_add,pA,add_smul]
      exact (H0 (g c₁)).tsum_add (H0 (g c₂))
     map_smul' := fun r c => by
      simp_rw [lp.coeFn_smul,pS,qM,mul_smul,C9]
      exact ((H0 (g c)).hasSum.const_smul r).tsum_eq }
   p (fun c => by
    dsimp; rw [lW z1]
    simp only [Gc,j9,v3,inv_one]; exact (H8 (g c)).trans_eq (by
     simp_rw [y3,l,u5 _ p,tsum_mul_left]))
 refine ⟨J,3 * p / 4,by positivity,fun c => ?_⟩
 have y : ∀ j (i : ℕ), i < R ^ j →
  ‖((J c).1 : ℕ → Q) (Nat.pair j i)‖ = ‖c j‖ * ((R : ℝ) ^ j) ^ (-(1 / p)) := by
  intro j i hi; have S : HasSum (fun m => c m • u m) (J c) := (H0 (g c)).hasSum
  have V : Tendsto (fun K => ∑ m ∈ Finset.range K, c m • u m) atTop (𝓝 (J c)) := S.tendsto_sum_nat
  have T : ∀ K, j < K → (((∑ m ∈ Finset.range K, c m • u m).1 : ℕ → Q) (Nat.pair j i)) =
    c j * ((((R : ℝ) ^ j) ^ (-(1 / p)) : ℝ) : Q) := fun K hK => by
   rw [bo]; dsimp only; rw [sE j]
   · simp only [u,bp,bo,bm,qM]
     rw [sE i (fun i' _ W => F7 (fun h => W (E6.mp (F6.mp h)).2.symm) _)
      (fun h => absurd (mF.mpr hi) h),
      iM (mem_singleton _) _, u2, u5]
   · intro m _ h6
     simp only [u,bp,bo,bm,qM]; rw [sZ fun i' _ => F7 (fun h => h6 (E6.mp (F6.mp h)).1.symm) _,
      u3, u3]
   · exact fun h => absurd (mF.mpr hK) h
  have F : ∀ K, j < K → p * ‖((J c).1 : ℕ → Q) (Nat.pair j i) - c j *
    ((((R : ℝ) ^ j) ^ (-(1 / p)) : ℝ) : Q)‖ ≤
    ‖J c - ∑ m ∈ Finset.range K, c m • u m‖ := fun K hK => by
   set d := J c - ∑ m ∈ Finset.range K, c m • u m; have Y : ‖(d.1 : ℕ → Q) (Nat.pair j i)‖ =
    ‖((J c).1 : ℕ → Q) (Nat.pair j i) - c j * ((((R : ℝ) ^ j) ^ (-(1 / p)) : ℝ) : Q)‖ := by
    have t : d.1 = (J c).1 - (∑ m ∈ Finset.range K, c m • u m).1 := (v2 _ _).symm
    have ha := bg (Gh (J c).1 (∑ m ∈ Finset.range K, c m • u m).1) (Nat.pair j i)
    rw [t,ha,Pi.sub_apply,T K hK]
   have v : eN Measure.count p 1
    (({Nat.pair j i} : Set ℕ).indicator fun _ => (d.1 : ℕ → Q) (Nat.pair j i)) ≤
    eN Measure.count p 1 (d.1 : ℕ → Q) :=
    al p (aA _ fun n => by by_cases h : n = Nat.pair j i <;> simp [h])
   rw [as Measure.count f,Measure.count_singleton,ENNReal.one_rpow,u2] at v
   have D := tM d.2.ne v; rwa [tU,tO f.le,ENNReal.coe_toReal,x0,Y,← LS.nd] at D
  have h0 : ‖((J c).1 : ℕ → Q) (Nat.pair j i) - c j * ((((R : ℝ) ^ j) ^ (-(1 / p)) : ℝ) : Q)‖ = 0 :=
   v8 (D8 fun e hε => by
    obtain ⟨K0,hh⟩ := (tP.mp V) (p * e) (u7 f hε)
    have h1 := F (max K0 (j + 1)) (Nat.lt_of_succ_le (x1 _ _))
    have h2 := hh (max K0 (j + 1)) (x2 _ _); rw [y5,y4] at h2
    rw [zero_add]; exact le_of_mul_le_mul_left (h1.trans h2.le) f) (nN _)
  rw [sub_eq_zero.mp (norm_eq_zero.mp h0),y1,rO,aP (rF (by positivity) _)]
 have q : ∀ K : ℕ, (3 * p / 4) * (∑ j ∈ Finset.range K, ‖c j‖) ≤ ‖J c‖ := fun K => by
  let h : ℕ → ℝ := fun j => ‖c j‖ * ((R : ℝ) ^ j) ^ (-(1 / p)); have h8 : ∀ s ∈ Ioi (0 : ℝ), ofReal
   ((3 / 4 : ℝ) * ∑ j ∈ Finset.range K, if s < h j then ((R : ℝ) ^ (1 / p)) ^ j else 0) ≤
   Measure.count {n : ℕ | ofReal s < (‖((J c).1 : ℕ → Q) n‖₊ : R8)} ^ (1 / p) := fun s hs => by
   let A := (Finset.range K).filter fun j => s < h j; by_cases C : A.Nonempty
   · set jm := A.max' C
     have hD : jm ∈ A := Finset.max'_mem A C; have G : (∑ j ∈ A, ((R : ℝ) ^ (1 / p)) ^ j) ≤
      (4 / 3 : ℝ) * ((R : ℝ) ^ (1 / p)) ^ jm := by
      calc _ = ((R : ℝ) ^ (1 / p)) ^ jm * ∑ j ∈ A, (((R : ℝ) ^ (1 / p))⁻¹) ^ (jm - j) := by
            rw [sM]; refine sC rfl fun j hj => ?_; have v : j ≤ jm := Finset.le_max' A j hj
            have x : 0 < (R : ℝ) ^ (1 / p) := rF (by positivity) _
            rw [inv_pow, eq_comm, mul_inv_eq_iff_eq_mul₀ (pow_pos x _).ne', ← pow_add,
             Nat.add_sub_of_le v]
        _ ≤ ((R : ℝ) ^ (1 / p)) ^ jm * ∑ k ∈ Finset.range (jm + 1), ((4 : ℝ)⁻¹) ^ k := by
            refine gL ?_ (by positivity)
            have o : InjOn (fun j => jm - j) A := fun a ha b hb he => by
             dsimp only at he; have := Finset.le_max' A a ha; have := Finset.le_max' A b hb;
              omega
            calc (∑ j ∈ A, (((R : ℝ) ^ (1 / p))⁻¹) ^ (jm - j))
              ≤ ∑ j ∈ A, ((4 : ℝ)⁻¹) ^ (jm - j) := sL fun j _ =>
                  A4 (by positivity) (inv_anti₀ (by norm_num) Z) _
              _ = ∑ k ∈ A.image (fun j => jm - j), ((4 : ℝ)⁻¹) ^ k := (B6 o).symm
              _ ≤ _ := B7
                  (fun k hk => by obtain ⟨j,_,rfl⟩ := mB.mp hk
                                  exact mF.mpr (by omega))
                  (fun _ _ _ => by positivity)
        _ ≤ ((R : ℝ) ^ (1 / p)) ^ jm * (4 / 3 : ℝ) := gL (by
            have X : ∀ N, (∑ k ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ k) =
             (4 / 3 : ℝ) * (1 - ((4 : ℝ)⁻¹) ^ N) := fun N => by
             induction N with
             | zero => simp
             | succ n ih => rw [sR,ih,pow_succ]; ring
            rw [X]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹) (jm + 1)])
            (by positivity)
        _ = _ := u5 _ _
     have M : ((R ^ jm : ℕ) : R8) ≤
      Measure.count {n : ℕ | ofReal s < (‖((J c).1 : ℕ → Q) n‖₊ : R8)} := by
      let B : Finset ℕ := (Finset.range (R ^ jm)).image (Nat.pair jm); have t : (B : Set ℕ) ⊆
       {n : ℕ | ofReal s < (‖((J c).1 : ℕ → Q) n‖₊ : R8)} := fun n hn => by
       obtain ⟨i,hi,rfl⟩ := mB.mp hn; refine pM.mpr ?_
       rw [← oC,x0,y jm i (mF.mp hi)]; exact (oK hs.le).mpr (mH.mp hD).2
      calc ((R ^ jm : ℕ) : R8) = Measure.count (B : Set ℕ) := by
            rw [cS,cJ _ fun _ _ he => (E6.mp he).2,B0]
        _ ≤ _ := mM t
     rw [← I1]; refine (oL (show (3 / 4 : ℝ) * ∑ j ∈ A, ((R : ℝ) ^ (1 / p)) ^ j ≤
      ((R : ℝ) ^ (1 / p)) ^ jm by linarith)).trans ?_
     rw [← rC ((R : ℝ) ^ (1 / p)) jm, ← rM (cA R), u5 (1 / p), rM (cA R), rC,
      ← oW (by positivity) (by positivity)]
     exact eR (by simpa using M) (by positivity)
   · rw [← I1]
     change ofReal (3 / 4 * ∑ a ∈ A, ((R : ℝ) ^ (1 / p)) ^ a) ≤ _
     rw [Finset.not_nonempty_iff_eq_empty.mp C]; simp
  have z := q2 (μ := volume) mG h8
  have O : (∫⁻ s in Ioi (0 : ℝ), ofReal ((3 / 4 : ℝ) * ∑ j ∈ Finset.range K,
   if s < h j then ((R : ℝ) ^ (1 / p)) ^ j else 0)) =
   ofReal ((3 / 4 : ℝ) * ∑ j ∈ Finset.range K, ‖c j‖) := by
   have ho : ∀ s ∈ Ioi (0 : ℝ), ofReal ((3 / 4 : ℝ) * ∑ j ∈ Finset.range K,
    if s < h j then ((R : ℝ) ^ (1 / p)) ^ j else 0) =
    ofReal (3 / 4 : ℝ) * ∑ j ∈ Finset.range K, (Ioo (0 : ℝ) (h j)).indicator
      (fun _ => ofReal (((R : ℝ) ^ (1 / p)) ^ j)) s := fun s hs => by
    rw [oM (by norm_num),q0 fun j _ => by split_ifs <;> positivity]
    refine x8 _ (sC rfl fun j _ => ?_)
    by_cases hj : s < h j
    · rw [x5 hj,iM (s := Ioo (0 : ℝ) (h j)) ⟨hs,hj⟩ _]
    · rw [x6 hj,F7 (s := Ioo (0 : ℝ) (h j)) (fun hm => hj hm.2) _,oZ]
   have h7 : Mb fun s : ℝ => ∑ j ∈ Finset.range K, (Ioo (0 : ℝ) (h j)).indicator
    (fun _ => ofReal (((R : ℝ) ^ (1 / p)) ^ j)) s :=
    sP _ fun _ _ => mK.indicator mO
   rw [lG mG ho,lJ _ h7,lF _ fun _ _ => mK.indicator mO]
   have E : ∀ j, (∫⁻ s in Ioi (0 : ℝ), (Ioo (0 : ℝ) (h j)).indicator
    (fun _ => ofReal (((R : ℝ) ^ (1 / p)) ^ j)) s) =
    ofReal ‖c j‖ := fun j => by
    rw [setLIntegral_indicator mO,lK,A8 A9,vO,v1,← oM (by positivity)]
    congr 1; dsimp [h]; have h9 : (0 : ℝ) < (R : ℝ) ^ j := by positivity
    rw [← rC ((R : ℝ) ^ (1 / p)) j, ← rM (cA R), u5 (1 / p), rM (cA R), rC, u6, ← rA h9,
     add_neg_cancel, Real.rpow_zero, u2]
   simp_rw [E]; rw [← q0 fun _ _ => nN _,← oM (by norm_num)]
  rw [O] at z; have hE : ofReal ((3 * p / 4) * ∑ j ∈ Finset.range K, ‖c j‖) ≤
   eN Measure.count p 1 ((J c).1 : ℕ → Q) := by
   rw [ar Measure.count f, show (3 * p / 4) * (∑ j ∈ Finset.range K, ‖c j‖) =
     p * ((3 / 4) * ∑ j ∈ Finset.range K, ‖c j‖) by ring,
    oM f.le]
   exact mul_le_mul_right z _
  have D := tM (J c).2.ne hE; rwa [tO (by positivity),← LS.nd] at D
 rw [lW z1]; simp only [Gc,j9,v3,inv_one]
 have w : Sm fun j => ‖c j‖ := by simpa using (lp.memℓp c).summable z1
 exact le_of_tendsto (w.hasSum.tendsto_sum_nat.const_mul (3 * p / 4))
  (j8 q)

/-- Nonreflexivity witness: `ℓ₁(𝕜)` embeds isomorphically into `ℓ_{p,1}(𝕜)` (`1 ≤ p`). -/
theorem l1_isomorphicallyEmbeds_lorentzSeq (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 ≤ p) (A : Type*)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A) :
 IsomorphicallyEmbeds 𝕜 (lp (fun _ : ℕ => 𝕜) 1) A :=
 haveI : Fact (1 ≤ p) := ⟨hp⟩; (cY 𝕜 hp).trans
  (IE.oe (aC 𝕜 Measure.count p A hA).symm)
private lemma cZ (Q : Type*) [RK Q] : haveI : Fact (1 ≤ (1 : ℝ)) := ⟨v9⟩
 IC Q (be Q 1) (bf Q 1) := by
 have : Fact (1 ≤ (1 : ℝ)) := ⟨v9⟩; have i : ∀ x : be Q 1, Sm (fun n => ‖(x.1 : ℕ → Q) n‖) ∧
  (∑' n, ‖(x.1 : ℕ → Q) n‖) = ‖x‖ := fun x => by
  have o := bi Measure.count x.1.aemeasurable; rw [lintegral_count] at o
  have r : (∑' n, (‖(x.1 : ℕ → Q) n‖₊ : R8)) ≠ ⊤ := o.symm ▸ x.2.ne
  have hs : Sm fun n => ‖(x.1 : ℕ → Q) n‖ := by
   have : Sm fun n => (‖(x.1 : ℕ → Q) n‖₊ : NNReal) := ENNReal.tsum_coe_ne_top_iff_summable.mp r
   exact NNReal.summable_coe.mpr this
  refine ⟨hs,?_⟩
  have hc : (∑' n, (‖(x.1 : ℕ → Q) n‖₊ : R8)) = ofReal (∑' n, ‖(x.1 : ℕ → Q) n‖) := by
   rw [j1 (fun _ => nN _) hs]; exact tsum_congr fun n => (oC (p := ‖(x.1 : ℕ → Q) n‖₊)).symm
  rw [LS.nd,← o,hc,tO (tsum_nonneg fun _ => nN _)]
 let blk : ℕ → bf Q 1 := fun n =>
  ⟨AEEqFun.mk ((cR n).indicator fun _ => (((2 : ℝ) ^ (n + 1) : ℝ) : Q))
   (G8.indicator mO), by
   rw [ak 1 1 (aK _ _),as uI z1,cX]; exact eL (eL G0 G2)
    (by simp [ENNReal.ofReal_lt_top])⟩
 have j : ∀ n, ‖blk n‖ = 1 := fun n => by
  rw [LS.nd,ak 1 1 (aK _ _),as uI z1,cX]
  simp only [o1, u1, v3, inv_one, ENNReal.rpow_one, ← oC, x0, rO,
   aP (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1)),
   ← oM (pow_nonneg z2 (n + 1))]
  have h1 : (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (-((n : ℤ) + 1)) = 1 := by
   rw [← zpow_natCast,← zpow_add₀ (by norm_num)]; push_cast; simp
  rw [h1,o1,Gc]
 have a : ∀ x : be Q 1, Sm fun n => ‖(x.1 : ℕ → Q) n • blk n‖ := fun x => by
  simpa [norm_smul,j] using (i x).1
 let J : be Q 1 →L[Q] bf Q 1 := LinearMap.mkContinuous
   { toFun := fun x => ∑' n, (x.1 : ℕ → Q) n • blk n
     map_add' := fun x y => by
      have ha := bg (aB x.1 y.1)
      simp_rw [show ∀ n, (((x + y).1 : ℕ → Q) n) = (x.1 : ℕ → Q) n + (y.1 : ℕ → Q) n
       from fun n => ha n, add_smul]
      exact (H0 (a x)).tsum_add (H0 (a y))
     map_smul' := fun c x => by
      have hs := bg (aS c x.1); simp_rw [LS.val_smul,hs,pS,qM,mul_smul,C9]
      exact ((H0 (a x)).hasSum.const_smul c).tsum_eq }
   1 (fun x => by
    dsimp; rw [u1]
    exact (H8 (a x)).trans_eq (by
     simp_rw [y3,j,u2]; exact (i x).2))
 let Rfn : bf Q 1 → ℕ → Q := fun f n => ∫ t in cR n, (f.1 : ℝ → Q) t ∂uI
 have b : ∀ f : bf Q 1, eN Measure.count 1 1 (Rfn f) ≤ ofReal ‖f‖ := fun f => by
  rw [← bi Measure.count mD.aemeasurable,lintegral_count,LS.on,← bi uI f.1.aemeasurable]
  calc (∑' n, (‖Rfn f n‖₊ : R8))
    ≤ ∑' n, ∫⁻ t in cR n, (‖(f.1 : ℝ → Q) t‖₊ : R8) ∂uI := eT fun n => by
         rw [← F4]; exact (enorm_integral_le_lintegral_enorm (f.1 : ℝ → Q)).trans_eq
          (lC fun _ => F4 _)
    _ = ∫⁻ t in ⋃ n, cR n, (‖(f.1 : ℝ → Q) t‖₊ : R8) ∂uI := (lU (fun _ => mO) (fun _ _ h => cW h)
         (fun t => (‖(f.1 : ℝ → Q) t‖₊ : R8))).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _
 have k : ∀ f : bf Q 1, Ig (f.1 : ℝ → Q) uI := fun f => ⟨f.1.aestronglyMeasurable, by
   rw [fB]; simpa [enorm_eq_nnnorm,bi unitIntervalMeasure f.1.aemeasurable] using f.2⟩
 let R : bf Q 1 →L[Q] be Q 1 := LinearMap.mkContinuous
   { toFun := fun f => ⟨AEEqFun.mk (Rfn f) mD.aestronglyMeasurable, by
      rw [ak 1 1 (aK _ _)]; exact lX (b f) G0⟩
     map_add' := fun f g => LS.ext (AEEqFun.ext <| aA _ fun n => by
     have h1 := bg (aK (Rfn (f + g)) mD.aestronglyMeasurable) n
     have h2 := bg (aB (AEEqFun.mk (Rfn f) mD.aestronglyMeasurable)
      (AEEqFun.mk (Rfn g) mD.aestronglyMeasurable)) n
     have h3 := bg (aK (Rfn f) mD.aestronglyMeasurable) n
     have h4 := bg (aK (Rfn g) mD.aestronglyMeasurable) n
     refine h1.trans (Eq.trans ?_ (h2.trans (congrArg₂ (· + ·) h3 h4)).symm)
     dsimp [Rfn]; have ha : ((f + g).1 : ℝ → Q) =ᵐ[uI]
      fun t => (f.1 : ℝ → Q) t + (g.1 : ℝ → Q) t :=
      aB f.1 g.1
     rw [integral_congr_ae (ae_restrict_of_ae ha), integral_add (k f).integrableOn
      (k g).integrableOn])
     map_smul' := fun c f => LS.ext (AEEqFun.ext <| aA _ fun n => by
     have h1 := bg (aK (Rfn (c • f)) mD.aestronglyMeasurable) n
     have h2 := bg (aS c (AEEqFun.mk (Rfn f) mD.aestronglyMeasurable)) n
     have h3 := bg (aK (Rfn f) mD.aestronglyMeasurable) n
     refine h1.trans (Eq.trans ?_ (h2.trans (x8 (c • ·) h3)).symm)
     dsimp [Rfn]; have hs : ((c • f).1 : ℝ → Q) =ᵐ[uI] c • (f.1 : ℝ → Q) := aS c f.1
     rw [integral_congr_ae (ae_restrict_of_ae hs)]; exact integral_smul c (f.1 : ℝ → Q)) }
   1 (fun f => by
    dsimp [LinearMap.coe_mk,AddHom.coe_mk]
    have C : (AEEqFun.mk (Rfn f) mD.aestronglyMeasurable : ℕ → Q) =ᵐ[Measure.count] Rfn f := aK _ _
    rw [u1]; change (eN Measure.count 1 1 (AEEqFun.mk (Rfn f) _)).toReal ≤ ‖f‖
    rw [ak 1 1 C]; simpa [ENNReal.toReal_ofReal (norm_nonneg f)] using tM oF (b f))
 have l : ∀ m n, (R (blk m)).1 n = if m = n then (1 : Q) else 0 := fun m n => by
  rw [show (R (blk m)).1 n = Rfn (blk m) n from bg (aK _ _) n]; dsimp [Rfn,blk]
  rw [integral_congr_ae (ae_restrict_of_ae (aK _ _))]; by_cases h : m = n
  · subst h
    have B : MT (cR m) := mO; rw [x5 rfl, setIntegral_congr_fun B fun t ht => iM ht _,
     setIntegral_const, Measure.real, cX,
     tO (by positivity), Algebra.smul_def, RCLike.algebraMap_eq_ofReal,
     ← RCLike.ofReal_mul]
    have h1 : (2 : ℝ) ^ (-((m : ℤ) + 1)) * (2 : ℝ) ^ (m + 1) = 1 := by
     rw [← zpow_natCast,← zpow_add₀ (by norm_num)]; push_cast; simp
    rw [h1,RCLike.ofReal_one]
  · have q : MT (cR n) := mO
    rw [x6 h, setIntegral_congr_fun q fun t ht => F7 (fun hm => dL.mp (cW h) hm ht) _,
     integral_zero]
 refine ⟨J,R,fun x => LS.ext (AEEqFun.ext <| aA _ fun n => ?_)⟩
 have w : HasSum (fun m => R ((x.1 : ℕ → Q) m • blk m)) (R (J x)) :=
  ((H0 (a x)).hasSum).map R R.continuous
 have s : ∀ K, n < K → ((∑ m ∈ Finset.range K, R ((x.1 : ℕ → Q) m • blk m)).1 : ℕ → Q) n =
  (x.1 : ℕ → Q) n := fun K hK => by
  rw [bo]; simp_rw [map_smul,bp,l,qM]
  rw [sE n (fun m _ z => by simp [z]) (fun h => absurd (mF.mpr hK) h), x5 rfl, u2]
 refine sub_eq_zero.mp (norm_eq_zero.mp (v8 (D8 fun e hε => ?_) (nN _)))
 obtain ⟨K0,A⟩ := (tP.mp w.tendsto_sum_nat) e hε; set K := max K0 (n + 1)
 have h1 : ‖((R (J x)).1 : ℕ → Q) n - (x.1 : ℕ → Q) n‖ ≤
  ‖R (J x) - ∑ m ∈ Finset.range K, R ((x.1 : ℕ → Q) m • blk m)‖ := by
  set d := R (J x) - ∑ m ∈ Finset.range K, R ((x.1 : ℕ → Q) m • blk m)
  have q : (d.1 : ℕ → Q) n = ((R (J x)).1 : ℕ → Q) n - (x.1 : ℕ → Q) n := by
   have u := bg (Gh (R (J x)).1
    (∑ m ∈ Finset.range K, R ((x.1 : ℕ → Q) m • blk m)).1) n
   have v : d.1 = (R (J x)).1 - (∑ m ∈ Finset.range K, R ((x.1 : ℕ → Q) m • blk m)).1 :=
    (v2 _ _).symm
   rw [v,u,Pi.sub_apply,s K (Nat.lt_of_succ_le (x1 _ _))]
  rw [← q,← (i d).2]; exact (i d).1.le_tsum n fun _ _ => norm_nonneg _
 have h2 := A K (x2 _ _); rw [y5,y4] at h2; linarith

/-- Complemented projective-tensor embedding at the lower threshold `p = q = 1`. -/
theorem endpoint_p1_projectiveTensor_embeds.{u} (𝕜 : Type u) [RCLike 𝕜] (A B X P Q : Type u)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
 [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
 [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
 [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [CompleteSpace Q]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) 1 1 A)
 (hB : IsLorentzSpace 𝕜 (volume.restrict (Ioo (0 : ℝ) 1)) 1 1 B)
 (hP : IsProjectiveTensor 𝕜 A X P) (hQ : IsProjectiveTensor 𝕜 B X Q) :
 IsomorphicallyEmbeds 𝕜 P Q := by
 have : Fact (1 ≤ (1 : R)) := ⟨v9⟩; obtain ⟨J₀,R₀,b⟩ := cZ 𝕜
 have eA := aC 𝕜 Measure.count 1 A hA; have eB := aC 𝕜 uI 1 B hB
 have c : IC 𝕜 A B := ⟨eB.symm.toContinuousLinearMap.comp (J₀.comp eA.toContinuousLinearMap),
   eA.symm.toContinuousLinearMap.comp (R₀.comp eB.toContinuousLinearMap),
   fun a => by simp [b]⟩
 have d := IC.pt c ⟨ContinuousLinearMap.id 𝕜 X,ContinuousLinearMap.id 𝕜 X,fun _ => rfl⟩
 have eP := aY hP PT.ip; have eQ := aY PT.ip hQ
 exact (IE.oe eP.toContinuousLinearEquiv).trans <| d.isomorphicallyEmbeds.trans
  (IE.oe eQ.toContinuousLinearEquiv)
private lemma c0 {W : Type*} [MS W] [StandardBorelSpace W] (K : Type*) [RK K] (u : Measure W) [PM u]
 :
 Nonempty (Lp K 1 u →ₗᵢ[K] Lp K 1 uI) := by
 set emb : W → R := embeddingReal W
 have b : MeasurableEmbedding emb := H9 W
 set v : Measure R := Measure.map emb u; have : PM v := (q7 b.measurable.aemeasurable).mpr ‹_›
 let F : R → R := fun x => (v (Iic x)).toReal; have j : Monotone F := fun _ _ h => tM (mT _ _)
  (mM (Iic_subset_Iic.mpr h))
 let q : R → R := fun t => if t ∈ Ioo (0 : R) 1 then sInf {x : R | t ≤ F x} else 0
 have p : ∀ t ∈ Ioo (0 : R) 1, ∀ a : R, q t ≤ a ↔ t ≤ F a := by
  intro t ht a; have O : {x : R | t ≤ F x}.Nonempty := by
   have M : (⋃ n : ℕ, Iic (n : R)) = univ := by
    ext x; simp only [uM,mem_Iic,mem_univ,iff_true]
    obtain ⟨n,hn⟩ := exists_nat_gt x; exact ⟨n,hn.le⟩
   have G : (⨆ n : ℕ, v (Iic (n : R))) = 1 := by
    rw [← (Monotone.measure_iUnion fun _ _ h => Iic_subset_Iic.mpr (by exact_mod_cast h)), M,
     measure_univ]
   have o : ofReal t < ⨆ n : ℕ, v (Iic (n : R)) := by rw [G,← o1]; exact (oJ z1).mpr ht.2
   obtain ⟨n,hn⟩ := lt_iSup_iff.mp o; exact ⟨n, (j3 tN).mp (hn.le.trans_eq (oT (mT _ _)).symm)⟩
  have D : BddBelow {x : R | t ≤ F x} := by
   have y : (⋂ n : ℕ, Iic (-(n : R))) = ∅ := by
    ext x; simp only [mem_iInter,mem_Iic,mem_empty_iff_false,iff_false,not_forall,not_le]
    obtain ⟨n,hn⟩ := exists_nat_gt (-x); exact ⟨n,by linarith⟩
   have k : Antitone fun n : ℕ => Iic (-(n : R)) := fun _ _ h =>
    Iic_subset_Iic.mpr (neg_le_neg (by exact_mod_cast h))
   have E : (⨅ n : ℕ, v (Iic (-(n : R)))) = 0 := by
    rw [← k.measure_iInter (fun _ => mQ.nullMeasurableSet) ⟨0,mT _ _⟩,y,mX]
   obtain ⟨n,hn⟩ := (iInf_lt_iff.mp (E.symm ▸ oP.mpr ht.1 : ⨅ n : ℕ, v (Iic (-(n : R))) < ofReal t))
   refine ⟨-(n : R),fun x hx => E4.mp fun o => not_le.mpr hn ?_⟩
   rw [← oT (mT v (Iic (-(n : R))))]; exact oL ((pM.mp hx).trans (j o.le))
  simp only [q,x5 ht]; refine ⟨fun Q => ?_,fun Z => csInf_le D (pM.mpr Z)⟩
  have k : Antitone fun n : ℕ => Iic (a + ((n : R) + 1)⁻¹) := fun _ _ h => Iic_subset_Iic.mpr (u8
    (inv_anti₀ (C6 _) (add_le_add_left (Nat.cast_le.mpr h) 1)) a)
  have y : (⋂ n : ℕ, Iic (a + ((n : R) + 1)⁻¹)) = Iic a := by
   ext x; simp only [mem_iInter,mem_Iic]
   refine ⟨fun h => D8 fun e hε => ?_, fun h n => h.trans (A6 (by positivity))⟩
   obtain ⟨n,hn⟩ := q8 hε; exact (h n).trans (u8 (by simpa [one_div] using hn.le) a)
  have L : v (Iic a) = ⨅ n : ℕ, v (Iic (a + ((n : R) + 1)⁻¹)) := by
   rw [← y,k.measure_iInter (fun _ => mQ.nullMeasurableSet) ⟨0,mT _ _⟩]
  have J : ofReal t ≤ v (Iic a) := L ▸ le_iInf fun n => by
   obtain ⟨x,Y,X⟩ := exists_lt_of_csInf_lt O
    (lX Q (A7 a (inv_pos.mpr (C6 n))))
   rw [← oT (mT v _)]; exact oL ((pM.mp Y).trans (j X.le))
  rw [← oT (mT v (Iic a))] at J; exact (j3 tN).mp J
 have m : Mb q := measurable_of_Iic fun a => by
  have H : q ⁻¹' Iic a = (Ioo (0 : R) 1 ∩ Iic (F a)) ∪ ((Ioo (0 : R) 1)ᶜ ∩
   if 0 ≤ a then univ else ∅) := by
   ext t; by_cases ht : t ∈ Ioo (0 : R) 1
   · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, ht, true_and, mem_compl_iff,
      not_true_eq_false, false_and, or_false, p t ht a]
   · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, ht, false_and, false_or,
      mem_compl_iff, not_false_eq_true, true_and, q]
     by_cases ha : 0 ≤ a <;> simp [ha]
  rw [H]; exact (mO.inter mQ).union
   (mO.compl.inter (by split_ifs <;> simp))
 have l : Measure.map q uI = v := by
  have : PM uI := ⟨by simp [unitIntervalMeasure,Real.volume_Ioo]⟩
  have : PM (uI.map q) := (q7 m.aemeasurable).mpr ‹_›; refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply m mQ,uI,unitIntervalMeasure,rS (m mQ)]
  have U : q ⁻¹' Iic a ∩ Ioo (0 : R) 1 = Ioo (0 : R) (F a) ∪
   (if 0 < F a ∧ F a < 1 then {F a} else ∅) := by
   have S : F a ≤ 1 := by simpa using tM q9 (prob_le_one (μ := v))
   ext t; simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_Ioo,mem_union]
   by_cases ht : 0 < t ∧ t < 1
   · rw [show (0 < t ∧ t < 1) = True from propext (iff_true_intro ht),and_true,p t ht a]
     refine ⟨fun h => ?_,fun h => ?_⟩
     · rcases lt_or_eq_of_le h with o | he
       · exact Or.inl ⟨ht.1,o⟩
       · exact Or.inr (by rw [← he,x5 ht]; exact mem_singleton _)
     · rcases h with h1 | h2
       · exact h1.2.le
       · split_ifs at h2 with hc
         · rw [F6.mp h2]
         · exact absurd h2 id
   · refine ⟨fun h => absurd h.2 ht,fun h => False.elim (ht ?_)⟩
     rcases h with h1 | h2
     · exact ⟨h1.1,h1.2.trans_le S⟩
     · split_ifs at h2 with hc
       · rwa [F6.mp h2]
       · exact False.elim h2
  have A : volume (if 0 < F a ∧ F a < 1 then ({F a} : Set R) else ∅) = 0 := by split_ifs <;> simp
  have hu : volume (Ioo (0 : R) (F a) ∪ (if 0 < F a ∧ F a < 1 then ({F a} : Set R) else ∅)) =
   volume (Ioo (0 : R) (F a)) :=
   v8 ((measure_union_le _ _).trans (by rw [A,u0]))
    (mM subset_union_left)
  rw [U,hu,vO,v1,oT (mT _ _)]
 let liftFn : Lp K 1 u → R → K := fun f => (Function.extend emb ((lA f).mk f) 0) ∘ q
 have r : ∀ f, AM (liftFn f) uI := fun f => by
  have B := (lA f).stronglyMeasurable_mk
  exact ((b.measurable_extend B.measurable mK).comp m).aestronglyMeasurable
 have i : ∀ {f1 f2 : W → K}, (f1 =ᵐ[u] f2) →
  (Function.extend emb f1 0 ∘ q) =ᵐ[uI] (Function.extend emb f2 0 ∘ q) := by
  intro f1 f2 h; have hν : Function.extend emb f1 0 =ᵐ[v] Function.extend emb f2 0 := by
   refine ae_iff.mpr ?_
   refine mA (s := _) (t := emb '' {w | f1 w ≠ f2 w}) (fun x hx => ?_) ?_
   · by_cases hr : ∃ w, emb w = x
     · obtain ⟨w,rfl⟩ := hr
       refine ⟨w,fun he => hx ?_,rfl⟩
       simp [b.injective.extend_apply,he]
     · simp [Function.extend_apply' _ _ _ hr] at hx
   · obtain ⟨T,P,V,z⟩ := exists_measurable_superset u {w | f1 w ≠ f2 w}
     rw [ae_iff.mp h] at z; refine mA (image_mono P) ?_
     rw [Measure.map_apply b.measurable (b.measurableSet_image.mpr V), preimage_image_eq _
      b.injective, z]
  rw [← l] at hν; exact ae_of_ae_map m.aemeasurable hν
 have g : ∀ f : Lp K 1 u, eLpNorm (liftFn f) 1 uI = eLpNorm f 1 u := by
  intro f; have B := (lA f).stronglyMeasurable_mk
  have N : Mb (Function.extend emb ((lA f).mk f) 0) := b.measurable_extend B.measurable mK
  rw [F3,F3]
  calc (∫⁻ t, ‖Function.extend emb ((lA f).mk f) 0 (q t)‖ₑ ∂uI)
    = ∫⁻ x, ‖Function.extend emb ((lA f).mk f) 0 x‖ₑ ∂v := by
        rw [← l]; exact (lintegral_map N.enorm m).symm
    _ = ∫⁻ w, ‖Function.extend emb ((lA f).mk f) 0 (emb w)‖ₑ ∂u := lintegral_map N.enorm
        b.measurable
    _ = ∫⁻ w, ‖(f : W → K) w‖ₑ ∂u := by
        simp_rw [b.injective.extend_apply]; exact lH ((lA f).ae_eq_mk.symm.mono
         fun _ h => x8 enorm h)
 have d : ∀ f, MemLp (liftFn f) 1 uI := fun f => ⟨r f,(g f).trans_lt (lP f).2⟩; refine ⟨{
  toFun := fun f => (d f).toLp (liftFn f)
  map_add' := fun f1 f2 => by
   rw [lE]; have C : (lA (f1 + f2)).mk (f1 + f2) =ᵐ[u]
    (lA f1).mk f1 + (lA f2).mk f2 :=
    (lA (f1 + f2)).ae_eq_mk.symm.trans <| (lB f1 f2).trans <|
     ((lA f1).ae_eq_mk.add (lA f2).ae_eq_mk)
   filter_upwards [(d (f1 + f2)).coeFn_toLp, i C, lB ((d f1).toLp _) ((d f2).toLp _),
    (d f1).coeFn_toLp, (d f2).coeFn_toLp] with t a₁ a₂ a₃ a₄ a₅
   rw [a₁,a₃,pA,a₄,a₅]; dsimp [liftFn,Function.comp_apply] at a₂ ⊢
   rw [a₂]; by_cases hr : ∃ w, emb w = q t
   · obtain ⟨w,hω⟩ := hr; rw [← hω]; simp [b.injective.extend_apply]
   · simp [Function.extend_apply' _ _ _ hr]
  map_smul' := fun c f => by
   dsimp [RingHom.id_apply]; rw [lE]; have C : (lA (c • f)).mk (c • f) =ᵐ[u]
    c • (lA f).mk f :=
    (lA (c • f)).ae_eq_mk.symm.trans <| (lS c f).trans ((lA f).ae_eq_mk.const_smul c)
   filter_upwards [(d (c • f)).coeFn_toLp, i C, lS c ((d f).toLp _),
    (d f).coeFn_toLp] with t a₁ a₂ a₃ a₄
   rw [a₁,a₃,pS,a₄]; dsimp [liftFn,Function.comp_apply] at a₂ ⊢
   rw [a₂]; by_cases hr : ∃ w, emb w = q t
   · obtain ⟨w,hω⟩ := hr; rw [← hω]; simp [b.injective.extend_apply]
   · simp [Function.extend_apply' _ _ _ hr]
  norm_map' := fun f => by dsimp [LinearMap.coe_mk,AddHom.coe_mk]; rw [lT,lD,g] }⟩
private noncomputable def c1 (n : ℕ) (w : R) : Bool := ⌊(2 : R) ^ (n + 1) * w⌋ % 2 == 1
private lemma c2 (n : ℕ) : Mb (c1 n) := by
 have hm : Mb fun w : R => ⌊(2 : R) ^ (n + 1) * w⌋ := measurable_to_countable' fun m => by
   have hs : (fun w : R => ⌊(2 : R) ^ (n + 1) * w⌋) ⁻¹' {m} =
    {w : R | (m : R) ≤ (2 : R) ^ (n + 1) * w} ∩
    {w : R | (2 : R) ^ (n + 1) * w < (m : R) + 1} := by
    ext w; simp [Int.floor_eq_iff]
   rw [hs]; exact (measurableSet_le mK (mK.mul E7)).inter
    (mV (mK.mul E7) mK)
 exact (mD (f := fun z : ℤ => z % 2 == 1)).comp hm
private lemma c3 (S : Finset ℕ) (pat : ℕ → Bool) : uI {w : R | ∀ n ∈ S, c1 n w = pat n} =
  ((2 : R8)⁻¹) ^ S.card := by
 have p : ∀ (K : ℕ) (b : Fin K → Bool),
  uI {w : R | ∀ i : Fin K, c1 i.1 w = b i} = ((2 : R8)⁻¹) ^ K := by
  intro K b; let code : (k : ℕ) → (Fin k → Bool) → ℕ := fun k f => ∑ i : Fin k,
   (if f i then 1 else 0) * 2 ^ (k - 1 - i.1)
  have c : ∀ m (f : Fin (m + 1) → Bool), code (m + 1) f = 2 * code m (fun i => f i.castSucc) +
    if f (Fin.last m) then 1 else 0 := fun m f => by
   dsimp [code]; rw [Gg,sM]
   simp only [Fin.val_castSucc,Fin.val_last,Nat.sub_self,pow_zero,u2]
   refine x8 (· + _) (sC rfl fun i _ => ?_)
   have hi : i.1 < m := i.2; rw [show m - i.1 = (m - 1 - i.1) + 1 by omega,pow_succ]; ring
  have d : ∀ k (f : Fin k → Bool), code k f < 2 ^ k := fun k => by
   induction k with
   | zero => intro _; exact Nat.zero_lt_one
   | succ m ih =>
    intro f; rw [c]; have := ih (fun i => f i.castSucc); rw [pow_succ]; split_ifs <;> omega
  have o : ∀ k (f : Fin k → Bool) (w : R), w ∈ Ioo (((code k f : ℕ) : R) / (2 : R) ^ k)
    ((((code k f : ℕ) : R) + 1) / (2 : R) ^ k) →
   ∀ i : Fin k, c1 i.1 w = f i := by
   intro k; induction k with
   | zero => intro _ _ _ i; exact Fin.elim0 i
   | succ m ih =>
    intro f w hω i; rw [c] at hω
    set c₀ := code m (fun j => f j.castSucc); set bit : ℕ := if f (Fin.last m) then 1 else 0
    have h1 : (2 * (c₀ : R) + (bit : R)) < (2 : R) ^ (m + 1) * w := by
     have := (div_lt_iff₀ (by positivity : (0 : R) < (2 : R) ^ (m + 1))).mp hω.1
     push_cast at this; linarith
    have h2 : (2 : R) ^ (m + 1) * w < (2 * (c₀ : R) + (bit : R)) + 1 := by
     have := (lt_div_iff₀ (by positivity : (0 : R) < (2 : R) ^ (m + 1))).mp hω.2
     push_cast at this; linarith
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have s : ⌊(2 : R) ^ (m + 1) * w⌋ = 2 * (c₀ : ℤ) + (bit : ℤ) :=
       Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1.le,by exact_mod_cast h2⟩
      simp only [c1,Fin.val_last,s]; cases hf : f (Fin.last m) <;> simp [bit,hf,Int.add_emod]
    · refine ih (fun l => f l.castSucc) w ⟨?_,?_⟩ j
      · rw [div_lt_iff₀ (by positivity)]
        have : (bit : R) ≥ 0 := cA bit; rw [pow_succ] at h1; linarith
      · rw [lt_div_iff₀ (by positivity)]
        have : (bit : R) ≤ 1 := by dsimp [bit]; split_ifs <;> norm_num
        rw [pow_succ] at h2; linarith
  let J' : Set R := Ioo ((code K b : R) / (2 : R) ^ K) (((code K b : R) + 1) / (2 : R) ^ K)
  have t : J' ⊆ Ioo (0 : R) 1 := fun w hω => ⟨(by positivity : (0 : R) ≤ _).trans_lt hω.1,
    hω.2.trans_le ((v5 (by positivity)).mpr
     (by exact_mod_cast Gq (d K b)))⟩
  have G : uI J' = ((2 : R8)⁻¹) ^ K := by
   rw [uI, unitIntervalMeasure, rS mO, A8 t, vO,
    show ((code K b : R) + 1) / (2 : R) ^ K - (code K b : R) / (2 : R) ^ K =
     ((2 : R)⁻¹) ^ K by rw [inv_pow]; ring,
    G3 (by norm_num), oV zero_lt_two, ENNReal.ofReal_ofNat]
  have Q : J' ⊆ {w : R | ∀ i : Fin K, c1 i.1 w = b i} := fun w hω i => o K b w hω i
  have B : Pairwise fun b₁ b₂ : Fin K → Bool =>
   Disjoint {w : R | ∀ i, c1 i.1 w = b₁ i} {w : R | ∀ i, c1 i.1 w = b₂ i} :=
   fun b₁ b₂ v => dL.mpr fun w h1 h2 => v (funext fun i => (h1 i).symm.trans (h2 i))
  have r : ∀ f : Fin K → Bool, MT {w : R | ∀ i : Fin K, c1 i.1 w = f i} := fun f => by
    have : {w : R | ∀ i : Fin K, c1 i.1 w = f i} = ⋂ i : Fin K, c1 i.1 ⁻¹' {f i} := by ext w; simp
    rw [this]; exact MeasurableSet.iInter fun i => (c2 i.1) (j7 _)
  have C : (∑ f : Fin K → Bool, uI {w : R | ∀ i, c1 i.1 w = f i}) = 1 := by
   rw [← measure_biUnion_finset (fun f1 _ f2 _ h => B h) (fun f _ => r f),
    show (⋃ f ∈ (Finset.univ : Finset (Fin K → Bool)), {w : R | ∀ i, c1 i.1 w = f i}) = univ by
     ext w; exact ⟨fun _ => mem_univ w, fun _ => uM.mpr ⟨fun i => c1 i.1 w,
       uM.mpr ⟨mU _,by intro _; rfl⟩⟩⟩]
   simp [unitIntervalMeasure,Real.volume_Ioo]
  have F : ∀ f : Fin K → Bool, ((2 : R8)⁻¹) ^ K ≤ uI {w : R | ∀ i, c1 i.1 w = f i} := fun f => by
   have O : uI (Ioo ((code K f : R) / (2 : R) ^ K) (((code K f : R) + 1) / (2 : R) ^ K)) =
    ((2 : R8)⁻¹) ^ K := by
    have M : Ioo ((code K f : R) / (2 : R) ^ K) (((code K f : R) + 1) / (2 : R) ^ K) ⊆
     Ioo (0 : R) 1 := fun w hω =>
     ⟨(by positivity : (0 : R) ≤ _).trans_lt hω.1, hω.2.trans_le
      ((v5 (by positivity)).mpr (by exact_mod_cast Gq (d K f)))⟩
    rw [uI, unitIntervalMeasure, rS mO, A8 M, vO,
     show ((code K f : R) + 1) / (2 : R) ^ K - (code K f : R) / (2 : R) ^ K =
      ((2 : R)⁻¹) ^ K by rw [inv_pow]; ring,
     G3 (by norm_num), oV zero_lt_two, ENNReal.ofReal_ofNat]
   exact O ▸ mM fun w hω i => o K f w hω i
  have q : (∑ _ : Fin K → Bool, ((2 : R8)⁻¹) ^ K) = 1 := by
   simp only [sK, cU, Fintype.card_fun, j6, Fintype.card_bool, nM, Go, Gp,
    ← mul_pow]
   rw [Gs (by norm_num) (by norm_num),one_pow]
  refine v8 (E4.mp fun H => ?_) (F b)
  have E : (∑ f : Fin K → Bool, (((2 : R8)⁻¹) ^ K).toReal) <
   ∑ f : Fin K → Bool, (uI {w : R | ∀ i, c1 i.1 w = f i}).toReal :=
   Finset.sum_lt_sum (fun f _ => tM (mT _ _) (F f))
    ⟨b,mU b,(ENNReal.toReal_lt_toReal (by simp) (mT _ _)).mpr H⟩
  rw [← Gl (fun _ _ => by simp), ← Gl (fun _ _ => mT _ _), q,
   C] at E
  exact lt_irrefl _ E
 set K := S.sup id + 1
 have y : ∀ n ∈ S, n < K := fun n hn => Nat.lt_succ_of_le (Gf (f := id) hn)
 let extSet : Finset (Fin K → Bool) := Finset.univ.filter
  fun b => ∀ n (hn : n ∈ S), b ⟨n,y n hn⟩ = pat n
 have z : {w : R | ∀ n ∈ S, c1 n w = pat n} =
  ⋃ b ∈ extSet, {w : R | ∀ i : Fin K, c1 i.1 w = b i} := by
  ext w; simp only [pM,uM,extSet,mH,mU,true_and]
  exact ⟨fun h => ⟨fun i => c1 i.1 w,fun n hn => h n hn,fun _ => rfl⟩,
   fun ⟨b,hb,hω⟩ n hn => (hω ⟨n,y n hn⟩).trans (hb n hn)⟩
 have A : extSet.card * 2 ^ S.card = 2 ^ K := by
  let T' : Finset (Fin K) := S.attach.image fun x => ⟨x.1,y x.1 x.2⟩
  have D : T'.card = S.card := by
   rw [cJ _ fun a b h => Subtype.ext (Fin.mk.inj h),Finset.card_attach]
  let e : extSet ≃ ({i : Fin K // i ∉ T'} → Bool) :=
   { toFun := fun b i => b.1 i.1
     invFun := fun g => ⟨fun i => if hi : i ∈ T' then pat i.1 else g ⟨i,hi⟩, mH.mpr ⟨mU _,
      fun n hn => x7 (mB.mpr ⟨⟨n,hn⟩, Finset.mem_attach _ _, rfl⟩)⟩⟩
     left_inv := fun b => Subtype.ext (funext fun i => by
      dsimp; split_ifs with hi
      · obtain ⟨⟨n,hn⟩, _, P⟩ := mB.mp hi
        have := (mH.mp b.2).2 n hn; simpa [← P] using this.symm
      · rfl)
     right_inv := fun g => funext fun i => dif_neg i.2 }
  have J : extSet.card = 2 ^ (K - S.card) := by
   have := Fintype.card_congr e
   simp only [Gk,Fintype.card_fun,Fintype.card_bool] at this
   have u : Fintype.card {i : Fin K // i ∉ T'} = K - S.card := by
    rw [Fintype.card_subtype_compl,j6,Gk,D]
   rw [this,u]
  have L : S.card ≤ K := by rw [← D]; exact T'.card_le_univ.trans_eq (j6 K)
  rw [J,← pow_add,Nat.sub_add_cancel L]
 rw [z, measure_biUnion_finset (fun b₁ _ b₂ _ v => dL.mpr fun w h1 h2 => v
   (funext fun i => (h1 i).symm.trans (h2 i)))
  (fun b _ => by
   rw [show {w : R | ∀ i : Fin K,c1 i.1 w = b i} = ⋂ i : Fin K,c1 i.1 ⁻¹' {b i} by ext; simp]
   exact MeasurableSet.iInter fun i => (c2 i.1) (j7 _))]
 simp only [p,sK,nM]; have N : (extSet.card : R8) = ((2 : R8) ^ K) * ((2 : R8)⁻¹) ^ S.card := by
  have h1 : (extSet.card : R8) * (2 : R8) ^ S.card = (2 : R8) ^ K := by exact_mod_cast A
  rw [← h1,u4,← mul_pow,Gs (by norm_num) (by norm_num),one_pow,u2]
 rw [N,mul_right_comm,← mul_pow,Gs (by norm_num) (by norm_num),one_pow,u1]
private noncomputable def c4 (j k : ℕ) (w : R) : Bool := Nat.rec true
 (fun i acc => c1 (Nat.pair j (Nat.pair k i)) w && acc) j
private lemma c5 (j k : ℕ) (w : R) :
 c4 j k w = true ↔ ∀ i ∈ Finset.range j, c1 (Nat.pair j (Nat.pair k i)) w = true := by
 have ihm : ∀ r, Nat.rec true (fun i acc => c1 (Nat.pair j (Nat.pair k i)) w && acc) r = true ↔
   ∀ i ∈ Finset.range r, c1 (Nat.pair j (Nat.pair k i)) w = true := by
  intro r; induction r with
  | zero => simp
  | succ r ihr =>
   simp only [Bool.and_eq_true,ihr,mF,Nat.lt_succ_iff]
   exact ⟨fun ⟨h1,h2⟩ i hi => (lt_or_eq_of_le hi).elim (fun h => h2 i h) (fun h => h ▸ h1),
    fun h => ⟨h r v9,fun i hi => h i hi.le⟩⟩
 exact ihm j
private lemma c6 (j k : ℕ) : Mb (c4 j k) := by
 have hm : ∀ r : ℕ, Mb fun w : R => @Nat.rec (fun _ => Bool) true
   (fun i acc => c1 (Nat.pair j (Nat.pair k i)) w && acc) r := by
  intro r; induction r with
  | zero => exact mK
  | succ r ihr =>
   exact (mD (f := fun p : Bool × Bool => p.1 && p.2)).comp
    ((c2 (Nat.pair j (Nat.pair k r))).prodMk ihr)
 exact hm j
private lemma c7 (j k : ℕ) : uI {w : R | c4 j k w = true} = ((2 : R8)⁻¹) ^ j := by
 let S := (Finset.range j).image fun i => Nat.pair j (Nat.pair k i); have a : S.card = j :=
  (cJ _ fun _ _ h => (E6.mp (E6.mp h).2).2).trans (B0 j)
 have b : {w : R | c4 j k w = true} = {w : R | ∀ n ∈ S, c1 n w = true} := by ext w; simp [c5,S]
 rw [b,c3,a]
private lemma c8 (j : ℕ) (A : Finset ℕ) (hA : A.card = 2 ^ j) :
 (1 / 2 : R) ≤ (uI {w : R | ∃ k ∈ A, c4 j k w = true}).toReal := by
 have l : ∀ k1 k2 : ℕ, k1 ≠ k2 → uI {w : R | c4 j k1 w = true ∧ c4 j k2 w = true} =
   ((2 : R8)⁻¹) ^ (2 * j) := fun k1 k2 z => by
  let S1 := (Finset.range j).image fun i => Nat.pair j (Nat.pair k1 i)
  let S2 := (Finset.range j).image fun i => Nat.pair j (Nat.pair k2 i)
  have o : Disjoint S1 S2 := I2.mpr fun n h1 h2 => by
   obtain ⟨i1,_,rfl⟩ := mB.mp h1; obtain ⟨i2,_,he⟩ := mB.mp h2; exact z (E6.mp (E6.mp he).2).1.symm
  have hc : ∀ k, ((Finset.range j).image fun i => Nat.pair j (Nat.pair k i)).card = j :=
   fun k => (cJ _ fun _ _ h => (E6.mp (E6.mp h).2).2).trans (B0 j)
  have u : {w : R | c4 j k1 w = true ∧ c4 j k2 w = true} =
   {w : R | ∀ n ∈ S1 ∪ S2, c1 n w = true} := by
   ext w; simp [c5,S1,S2,or_imp,forall_and]
  rw [u,c3,Finset.card_union_of_disjoint o,hc k1,hc k2,two_mul]
 let ind : ℕ → R → R := fun k w => if c4 j k w = true then 1 else 0
 have a : ∀ k, Mb (ind k) := fun k => Measurable.ite ((c6 j k) (j7 true)) mK mK
 have b : ∀ k, Ig (ind k) uI := fun k =>
  have : PM uI := ⟨by simp [unitIntervalMeasure,Real.volume_Ioo]⟩
  Integrable.of_bound (a k).aestronglyMeasurable 1
   (aA _ fun w => by dsimp [ind]; split_ifs <;> norm_num)
 have e : ∀ k, ∫ w, ind k w ∂uI = ((2 : R)⁻¹) ^ j := fun k => by
  have : ind k = {w : R | c4 j k w = true}.indicator (fun _ => (1 : R)) := by
   ext w; simp [ind,Set.indicator_apply]
  have f : MT {w : R | c4 j k w = true} := (c6 j k) (j7 true)
  rw [this,y8 _ f,qM,u2,Measure.real,c7]; simp [ENNReal.toReal_pow]
 have p : ∀ k1 k2, ∫ w, ind k1 w * ind k2 w ∂uI =
  if k1 = k2 then ((2 : R)⁻¹) ^ j else ((2 : R)⁻¹) ^ (2 * j) := fun k1 k2 => by
  by_cases h : k1 = k2
  · subst h; rw [x5 rfl,← e k1]; congr 1; ext w; dsimp [ind]; split_ifs <;> norm_num
  · rw [x6 h]
    have C : (fun w => ind k1 w * ind k2 w) =
     {w : R | c4 j k1 w = true ∧ c4 j k2 w = true}.indicator (fun _ => (1 : R)) := by
     ext w; by_cases h1 : c4 j k1 w = true <;> by_cases h2 : c4 j k2 w = true <;>
      simp [ind,h1,h2]
    have f : MT {w : R | c4 j k1 w = true ∧ c4 j k2 w = true} := ((c6 j k1) (j7 true)).inter
      ((c6 j k2) (j7 true))
    rw [C,y8 _ f,qM,u2,Measure.real,l k1 k2 h]; simp [ENNReal.toReal_pow]
 let N : R → R := fun w => ∑ k ∈ A, ind k w; let U : Set R := {w : R | ∃ k ∈ A, c4 j k w = true}
 have v : MT U := by
  rw [show U = ⋃ k ∈ A, {w | c4 j k w = true} by ext; simp [U]]
  exact Finset.measurableSet_biUnion A fun k _ => (c6 j k) (j7 true)
 have s : ∫ w, N w ∂uI = 1 := by
  rw [iJ A fun k _ => b k]; simp only [sK,e,hA,nM,Go,Gp,← mul_pow];
   norm_num
 have F : ∫ w, N w ^ 2 ∂uI ≤ 2 := by
  have c : (fun w => N w ^ 2) = fun w => ∑ k1 ∈ A, ∑ k2 ∈ A, ind k1 w * ind k2 w := by
   ext w; dsimp [N]; rw [sq,sN]; simp_rw [sM]
  have : PM uI := ⟨by simp [unitIntervalMeasure,Real.volume_Ioo]⟩
  have y : ∀ k1 k2, Ig (fun w => ind k1 w * ind k2 w) uI :=
   fun k1 k2 => Integrable.of_bound ((a k1).mul (a k2)).aestronglyMeasurable 1
    (aA _ fun w => by dsimp [ind]; split_ifs <;> norm_num)
  rw [c,iJ A fun k1 _ => F8 A fun k2 _ => y k1 k2]; simp_rw [iJ A fun k2 _ => y _ k2,p]
  calc (∑ k1 ∈ A, ∑ k2 ∈ A, if k1 = k2 then ((2 : R)⁻¹) ^ j else ((2 : R)⁻¹) ^ (2 * j))
    ≤ ∑ k1 ∈ A, ∑ k2 ∈ A, (((2 : R)⁻¹) ^ (2 * j) + if k1 = k2 then ((2 : R)⁻¹) ^ j else 0) :=
        sL fun k1 _ => sL fun k2 _ => by
         split_ifs <;> linarith [pow_nonneg (by norm_num : (0 : R) ≤ 2⁻¹) (2 * j)]
    _ = 2 := by
        simp only [sA,Finset.sum_ite_eq,sK,hA,nM,Go,Gp]
        have h1 : (2 : R) ^ j * ((2 : R)⁻¹) ^ j = 1 := by rw [← mul_pow]; norm_num
        have h2 : (2 : R) ^ j * ((2 : R) ^ j * ((2 : R)⁻¹) ^ (2 * j)) = 1 := by
         have D : (2 : R) ^ j * ((2 : R) ^ j * (((2 : R)⁻¹) ^ j * ((2 : R)⁻¹) ^ j)) =
          ((2 : R) ^ j * ((2 : R)⁻¹) ^ j) * ((2 : R) ^ j * ((2 : R)⁻¹) ^ j) := by ring
         rw [two_mul,pow_add,D,h1,u2]
        have G : (∑ x ∈ A, if x ∈ A then ((2 : R)⁻¹) ^ j else 0) = 1 := by
         rw [sC rfl fun x hx => x5 hx,sK,hA,nM,Go,Gp,h1]
        linarith
 have : PM uI := ⟨by simp [unitIntervalMeasure,Real.volume_Ioo]⟩
 have d : Ig (fun w => N w ^ 2) uI := Integrable.of_bound ((sP A fun k _ => a k).pow_const 2
   ).aestronglyMeasurable ((A.card : R) ^ 2) (aA _ fun w => by
    rw [rN (v7 _)]; exact A4 (sG fun k _ => by dsimp [ind]; split_ifs <;> norm_num)
     ((sL (g := fun _ => (1 : R)) fun k _ => by
      dsimp [ind]; split_ifs <;> norm_num).trans_eq (by simp)) 2)
 have m : ∀ t : R, 0 ≤ ∫ w, (U.indicator (fun _ => (1 : R)) w - t * N w) ^ 2
  ∂uI := fun _ => y6 fun _ => sq_nonneg _
 have h1 := m (1 / 2)
 have c : (fun w => (U.indicator (fun _ => (1 : R)) w - (1 / 2 : R) * N w) ^ 2) =
  fun w => U.indicator (fun _ => (1 : R)) w - N w + (1 / 4 : R) * N w ^ 2 := by
  ext w
  by_cases hω : w ∈ U
  · simp only [iM hω]; ring
  · have B : N w = 0 := sZ fun k hk => x6 fun hb => hω ⟨k,hk,hb⟩
    simp [Set.indicator_of_notMem hω,B]
 have r : Ig (U.indicator (fun _ => (1 : R))) uI := (integrable_indicator_iff v).mpr (y0 (mT _ _))
 have q : Ig N uI := F8 A fun k _ => b k
 have E : 0 ≤ (∫ w, (U.indicator (fun _ => (1 : R)) w - N w) ∂uI) +
  ∫ w, (1 / 4 : R) * N w ^ 2 ∂uI := by
  refine h1.trans_eq ?_
  rw [c]; exact integral_add (r.sub q) (d.const_mul _)
 clear h1; have h1 := E; rw [integral_sub r q,y8 _ v,qM,u2,Measure.real,s,iK] at h1; linarith
private lemma c9 (K : Type*) [RK K] (F : Finset ℕ) (z : ℕ → K) : (sqrt 3)⁻¹ * sqrt
 (∑ k ∈ F, ‖z k‖ ^ 2) ≤ ∫ t, ‖∑ k ∈ F, bD K (c1 k t) * z k‖ ∂uI := by
 let e : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Gk F)).symm
 have b : ∫ t, ‖∑ k ∈ F, bD K (c1 k t) * z k‖ ∂uI =
  bG (fun s : Fin F.card → Bool => ‖∑ r : Fin F.card, bD K (s r) * z (e r).1‖) := by
  let cyl : (Fin F.card → Bool) → Set R := fun s => {t : R | ∀ r : Fin F.card, c1 (e r).1 t = s r}
  have c : ∀ s, MT (cyl s) := fun s => by
   rw [show cyl s = ⋂ r, c1 (e r).1 ⁻¹' {s r} by ext; simp [cyl]]
   exact MeasurableSet.iInter fun r => (c2 _) (j7 _)
  have a : ∀ s, (uI (cyl s)).toReal = ((2 : R) ^ F.card)⁻¹ := fun s => by
   let pat : ℕ → Bool := fun k => if hk : k ∈ F then s (e.symm ⟨k,hk⟩) else false
   have f : cyl s = {t : R | ∀ k ∈ F, c1 k t = pat k} := by
    ext t; simp only [cyl,pM,pat]
    exact ⟨fun h k hk => by simpa [hk] using h (e.symm ⟨k,hk⟩),
                            fun h r => by simpa [(e r).2] using h (e r).1 (e r).2⟩
   rw [f,c3]; simp [ENNReal.toReal_pow,inv_pow]
  have g : (fun t => ‖∑ k ∈ F, bD K (c1 k t) * z k‖) = fun t => ∑ s : Fin F.card → Bool,
   (cyl s).indicator (fun _ => ‖∑ r : Fin F.card, bD K (s r) * z (e r).1‖) t := by
   ext t
   let σt : Fin F.card → Bool := fun r => c1 (e r).1 t; rw [sE σt
    (fun s _ d => F7 (fun h => d (funext fun r => (h r).symm)) _)
    (fun h => absurd (mU σt) h), iM (by intro _; rfl) _,
    ← B3 F]
   exact x8 norm (e.sum_comp fun x => bD K (c1 x.1 t) * z x.1).symm
  rw [g,iJ _ fun s _ => (y0 (mT _ _)).integrable_indicator (c s),bG,sM]
  exact sC rfl fun s _ => by rw [y8 _ (c s),qM,Measure.real,a s]
 rw [b]; refine (v0 ?_).trans (bV K fun r => z (e r).1)
 congr 2; rw [← B3 F]; exact (e.sum_comp fun x => ‖z x.1‖ ^ 2).symm
private noncomputable def da (K : Type*) [RK K] (p : R)
 (j : ℕ) (F : Finset ℕ) (c : ℕ → K) (q : R × R) : K :=
 (((2 : R) ^ ((j : R) / p) : R) : K) * ∑ k ∈ F, (if c4 j k q.1 = true then (1 : K) else 0) *
  (bD K (c1 k q.2) * c k)
private lemma db (K : Type*) [RK K] (p : R) (j : ℕ) (F : Finset ℕ) (c : ℕ → K) :
 Mb (da K p j F c) :=
 (sP F fun k _ => (Measurable.ite (((c6 j k).comp m1) (j7 true)) mK mK).mul
   (((mD (f := bD K)).comp ((c2 k).comp m2)).mul mK)).const_mul _
private lemma dc (K : Type*) [RK K] (p : R) (j : ℕ) (F : Finset ℕ) (c : ℕ → K) :
 Ig (da K p j F c) (unitIntervalMeasure.prod uI) := by
 have : PM uI := ⟨by simp [unitIntervalMeasure,Real.volume_Ioo]⟩
 exact Integrable.of_bound (db K p j F c).aestronglyMeasurable
  ((2 : R) ^ ((j : R) / p) * ∑ k ∈ F, ‖c k‖) (aA _ fun q => by
   dsimp [da]; rw [y1,rO,aP (by positivity)]
   exact gL ((nS _ _).trans (sL fun k _ => by split_ifs <;> simp [bE])) (by positivity))
private lemma dd (K : Type*) [RK K] {p : R} (h6 : 1 < p) (h7 : p < 2) :
 ∃ Cflat : R, 0 < Cflat ∧ ∀ (A : Finset ℕ) (s : ℕ → K), (∀ k ∈ A, ‖s k‖ = 1) → Sm
  (fun j => ∫ q, ‖da K p j A s q‖ ∂(unitIntervalMeasure.prod uI)) ∧
  (∑' j, ∫ q, ‖da K p j A s q‖
   ∂(unitIntervalMeasure.prod uI)) ≤ Cflat * (A.card : R) ^ (1 / p) := by
 have n : 0 < p := z1.trans h6; have : PM uI := ⟨by simp [unitIntervalMeasure,Real.volume_Ioo]⟩
 let ν2 : Measure (R × R) := unitIntervalMeasure.prod uI; let ker := da K p
 have J := db K p; have d := dc K p; set α1 : R := 1 / p - 1 / 2; have E : 0 < α1 := by
  dsimp [α1]; rw [sub_pos,one_div_lt_one_div (by norm_num) n]; exact h7
 set α2 : R := 1 - 1 / p; have y : 0 < α2 := sub_pos.mpr ((div_lt_one n).mpr h6)
 set Cflat : R := (2 : R) ^ α1 / ((2 : R) ^ α1 - 1) + 1 / (1 - (2 : R) ^ (-α2))
 have u : 0 < Cflat := add_pos (v4 (by positivity) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) E)))
  (v4 z1 (sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num)
   (neg_neg_of_pos y))))
 have C : ∀ (A : Finset ℕ) (s : ℕ → K), (∀ k ∈ A, ‖s k‖ = 1) → Sm (fun j => ∫ q, ‖ker j A s q‖ ∂ν2)
  ∧
  (∑' j, ∫ q, ‖ker j A s q‖ ∂ν2) ≤ Cflat * (A.card : R) ^ (1 / p) := by
  intro A s hσ; rcases A.eq_empty_or_nonempty with rfl | U
  · have h0 : ∀ j, ∫ q, ‖ker j ∅ s q‖ ∂ν2 = 0 := fun j => by simp [ker,da]
    simp_rw [h0]; refine ⟨summable_zero,?_⟩; rw [tsum_zero]; positivity
  set m : ℕ := A.card; have b : 0 < m := Finset.card_pos.mpr U
  have l : ∀ j : ℕ, ∫ q, ‖ker j A s q‖ ∂ν2 ≤
   min (sqrt (m : R) * ((2 : R) ^ α1) ^ j) ((m : R) * ((2 : R) ^ (-α2)) ^ j) := by
   intro j; have F : ∫ q, ‖ker j A s q‖ ∂ν2 ≤ (m : R) * ((2 : R) ^ (-α2)) ^ j := by
    calc ∫ q, ‖ker j A s q‖ ∂ν2
      ≤ ∫ q, (2 : R) ^ ((j : R) / p) * (∑ k ∈ A, if c4 j k q.1 = true then (1 : R) else 0) ∂ν2 :=
          y7 (d j A s).norm ((F8 A fun k _ => Integrable.of_bound
            (Measurable.ite (((c6 j k).comp m1) (j7 true)) mK mK
             ).aestronglyMeasurable 1 (aA _ fun _ => by split_ifs <;> norm_num)
            ).const_mul _) fun q => by
           dsimp [ker,da]; rw [y1, rO, aP (by
            positivity)]
           exact gL ((nS _ _).trans
            (sL fun k hk => by split_ifs <;> simp [hσ k hk,bE])) (by positivity)
      _ = (2 : R) ^ ((j : R) / p) * ((m : R) * ((2 : R)⁻¹) ^ j) := by
          have M : ∀ k, Ig
           (fun q : R × R => if c4 j k q.1 = true then (1 : R) else 0) ν2 := fun k =>
           Integrable.of_bound (Measurable.ite (((c6 j k).comp m1) (j7 true)) mK
            mK).aestronglyMeasurable 1
            (aA _ fun _ => by split_ifs <;> norm_num)
          rw [iK,iJ A fun k _ => M k]
          have hk : ∀ k, (∫ q : R × R, (if c4 j k q.1 = true then (1 : R) else 0) ∂ν2) =
           ((2 : R)⁻¹) ^ j := fun k => by
           have O : (fun q : R × R => if c4 j k q.1 = true then (1 : R) else 0) =
            ({w | c4 j k w = true} ×ˢ (univ : Set R)).indicator fun _ => 1 := by
            ext q; simp [Set.indicator_apply]
           have Y : MT ({w : R | c4 j k w = true} ×ˢ (univ : Set R)) := ((c6 j k) (j7 true)).prod
            MeasurableSet.univ
           rw [O,y8 _ Y,qM,u2,Measure.real,Measure.prod_prod,c7,measure_univ,u2]
           simp [ENNReal.toReal_pow]
          simp [hk,m]
      _ = (m : R) * ((2 : R) ^ (-α2)) ^ j := by
          rw [← rC ((2 : R) ^ (-α2)) j, ← rM z2, show ((2 : R)⁻¹) ^ j = (2 : R) ^ (-(j : R)) by
            rw [inv_pow,← rC,Real.rpow_neg z2],
           u6, ← rA zero_lt_two]
          congr 2; dsimp [α2]; ring
   have P : ∫ q, ‖ker j A s q‖ ∂ν2 ≤ sqrt (m : R) * ((2 : R) ^ α1) ^ j := by
    have c : Ig (fun q => ‖ker j A s q‖ ^ 2) ν2 := Integrable.of_bound
     ((J j A s).norm.pow_const 2).aestronglyMeasurable
      (((2 : R) ^ ((j : R) / p) * (m : R)) ^ 2) (aA _ fun q => by
       rw [rN (v7 _)]; refine A4 (nN _) ?_ 2; dsimp [ker,da]; rw [y1, rO, aP (by
        positivity)]
       exact gL ((nS _ _).trans ((sL (g := fun _ => (1 : R)) fun k hk => by
         split_ifs <;> simp [hσ k hk,bE]).trans_eq (by simp [m]))) (by positivity))
    have ho : ∫ q, ‖ker j A s q‖ ^ 2 ∂ν2 = (m : R) * (((2 : R) ^ α1) ^ j) ^ 2 := by
     rw [integral_prod _ c]; have G : ∀ w : R, ∫ t, ‖ker j A s (w, t)‖ ^ 2 ∂uI =
      ((2 : R) ^ ((j : R) / p)) ^ 2 * ∑ k ∈ A, if c4 j k w = true then (1 : R) else 0 := fun w => by
      let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Gk A)).symm
      let z : ℕ → K := fun k => (if c4 j k w = true then (1 : K) else 0) * s k
      have h1 : ∀ t, ‖ker j A s (w, t)‖ ^ 2 = ((2 : R) ^ ((j : R) / p)) ^ 2 *
       ‖∑ k ∈ A, bD K (c1 k t) * z k‖ ^ 2 := fun t => by
       dsimp [ker,da,z]; rw [y1, rO, aP (by
        positivity),
        mul_pow]
       exact x8 (_ * ·) (x8 (· ^ 2) (x8 norm (sC rfl fun _ _ => by ring)))
      simp_rw [h1]; rw [iK]; congr 1; let cyl : (Fin A.card → Bool) → Set R := fun o =>
       {t : R | ∀ r : Fin A.card, c1 (e r).1 t = o r}
      have S : ∀ o, MT (cyl o) := fun o => by
       rw [show cyl o = ⋂ r, c1 (e r).1 ⁻¹' {o r} by ext; simp [cyl]]
       exact MeasurableSet.iInter fun r => (c2 _) (j7 _)
      have hG : (fun t => ‖∑ k ∈ A, bD K (c1 k t) * z k‖ ^ 2) = fun t => ∑ o : Fin A.card → Bool,
       (cyl o).indicator (fun _ => ‖∑ r : Fin A.card, bD K (o r) * z (e r).1‖ ^ 2) t := by
       ext t; rw [sE (fun r => c1 (e r).1 t)
        (fun o _ N => F7 (fun h => N (funext fun r => (h r).symm)) _)
        (fun h => absurd (mU _) h), iM (by intro _; rfl) _,
        ← B3 A]
       exact x8 (· ^ 2)
        (x8 norm (e.sum_comp fun x => bD K (c1 x.1 t) * z x.1).symm)
      rw [hG,iJ _ fun o _ => (y0 (mT _ _)).integrable_indicator (S o)]
      have Q : ∀ o, (uI (cyl o)).toReal = ((2 : R) ^ A.card)⁻¹ := fun o => by
       let pat : ℕ → Bool := fun k => if hk : k ∈ A then o (e.symm ⟨k,hk⟩) else false
       have O : cyl o = {t : R | ∀ k ∈ A, c1 k t = pat k} := by
        ext t; simp only [cyl,pM,pat]
        exact ⟨fun h k hk => by simpa [hk] using h (e.symm ⟨k,hk⟩),
                                fun h r => by simpa [(e r).2] using h (e r).1 (e r).2⟩
       rw [O,c3]; simp [ENNReal.toReal_pow,inv_pow]
      simp_rw [y8 _ (S _),qM,Measure.real,Q,← sM]
      change bG (fun o => ‖∑ r, bD K (o r) * z (e r).1‖ ^ 2) = _; rw [bT]
      have Z := e.sum_comp (fun x : A => ‖z x.1‖ ^ 2); rw [Z,B3 A (fun k => ‖z k‖ ^ 2)]
      exact sC rfl fun k hk => by dsimp [z]; split_ifs <;> simp [hσ k hk]
     simp_rw [G]; have M : ∀ k, Ig
      (fun w : R => if c4 j k w = true then (1 : R) else 0) uI :=
      fun k => Integrable.of_bound (Measurable.ite ((c6 j k) (j7 true)) mK mK).aestronglyMeasurable
       1
       (aA _ fun _ => by split_ifs <;> norm_num)
     rw [iK,iJ A fun k _ => M k]
     have hk : ∀ k, (∫ w, (if c4 j k w = true then (1 : R) else 0) ∂uI) =
      ((2 : R)⁻¹) ^ j := fun k => by
      rw [show (fun w => if c4 j k w = true then (1 : R) else 0) =
       {w | c4 j k w = true}.indicator (fun _ => 1) by ext; simp [Set.indicator_apply],
       y8 _ (show MT {w : R | c4 j k w = true} from (c6 j k) (j7 true)),
       qM, u2, Measure.real, c7]
      simp [ENNReal.toReal_pow]
     simp only [hk,sK,nM,m]; rw [← rC ((2 : R) ^ ((j : R) / p)), ← rM z2,
      show ((2 : R)⁻¹) ^ j = (2 : R) ^ (-(j : R)) by rw [inv_pow,← rC,Real.rpow_neg z2],
      u6, ← rA zero_lt_two, ← rC ((2 : R) ^ α1),
      ← rC, ← rM z2, ← rM z2]
     congr 2; dsimp [α1]; ring
    set M' := sqrt (m : R) * ((2 : R) ^ α1) ^ j; have hW : 0 < M' := by positivity
    have hq : 0 ≤ ∫ q, (‖ker j A s q‖ - M') ^ 2 ∂ν2 := y6 fun _ => v7 _
    have V : (fun q => (‖ker j A s q‖ - M') ^ 2) =
     fun q => (‖ker j A s q‖ ^ 2 + M' ^ 2) - 2 * M' * ‖ker j A s q‖ := by ext; ring
    have hI : 0 ≤ (∫ q, ‖ker j A s q‖ ^ 2 ∂ν2 + ∫ _, M' ^ 2 ∂ν2) -
     ∫ q, 2 * M' * ‖ker j A s q‖ ∂ν2 := by
     have hD := integral_sub (f := fun q => ‖ker j A s q‖ ^ 2 + M' ^ 2)
      (g := fun q => 2 * M' * ‖ker j A s q‖)
      (c.add (integrable_const (M' ^ 2))) ((d j A s).norm.const_mul (2 * M'))
     have h9 := integral_add (f := fun q => ‖ker j A s q‖ ^ 2) (g := fun _ => M' ^ 2) c
      (integrable_const (M' ^ 2))
     rw [← h9,← hD]; exact hq.trans_eq (x8 (fun g => ∫ q, g q ∂ν2) V)
    rw [integral_const, probReal_univ, one_smul, iK, ho,
     show M' ^ 2 = (m : R) * (((2 : R) ^ α1) ^ j) ^ 2 by
      dsimp [M']; rw [mul_pow,sq_sqrt (cA m)]] at hI
    have h1 : 2 * M' * ∫ q, ‖ker j A s q‖ ∂ν2 ≤ 2 * M' * M' := by
     have he : (m : R) * (((2 : R) ^ α1) ^ j) ^ 2 = M' ^ 2 := by
      dsimp [M']; rw [mul_pow,sq_sqrt (cA m)]
     linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
   exact le_min P F
  have B : Sm fun j : ℕ => (m : R) * ((2 : R) ^ (-α2)) ^ j :=
   (summable_geometric_of_lt_one (by positivity)
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos y))).mul_left _
  have v : Sm fun j => ∫ q, ‖ker j A s q‖ ∂ν2 := Summable.of_nonneg_of_le
   (fun _ => y6 fun _ => nN _) (fun j => (l j).trans (x3 _ _)) B
  refine ⟨v,?_⟩
  set j₀ : ℕ := Nat.log 2 m + 1; have H : (m : R) < (2 : R) ^ j₀ := by
   exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m
  have L : (2 : R) ^ (j₀ - 1) ≤ (m : R) := by
   simpa [j₀] using (show (2 : R) ^ Nat.log 2 m ≤ m by exact_mod_cast Nat.pow_log_le_self 2 b.ne')
  rw [← v.sum_add_tsum_nat_add j₀]; have hO : (∑ j ∈ Finset.range j₀, ∫ q, ‖ker j A s q‖ ∂ν2) ≤
   ((2 : R) ^ α1 / ((2 : R) ^ α1 - 1)) * (m : R) ^ (1 / p) := by
   set r := (2 : R) ^ α1; have D : 1 < r := Real.one_lt_rpow (by norm_num) E
   have X : (∑ j ∈ Finset.range j₀, r ^ j) = (r ^ j₀ - 1) / (r - 1) := geom_sum_eq D.ne' j₀
   have h8 : r ^ j₀ ≤ r * (m : R) ^ α1 := by
    rw [show j₀ = (j₀ - 1) + 1 by simp [j₀], pow_succ, u5]
    refine gL ?_ (by positivity)
    rw [← rC,← rM z2,u5 α1,rM z2,rC]; exact rL (by positivity) L E.le
   calc _ ≤ sqrt (m : R) * ∑ j ∈ Finset.range j₀, r ^ j := by
         rw [sM]; exact sL fun j _ => (l j).trans (x4 _ _)
     _ ≤ sqrt (m : R) * (r * (m : R) ^ α1 / (r - 1)) :=
         gL (X ▸ div_le_div_of_nonneg_right (by linarith)
          (sub_pos.mpr D).le) (A2 _)
     _ = (r / (r - 1)) * (m : R) ^ (1 / p) := by
         have a : (0 : R) < m := cP.mpr b
         have : sqrt (m : R) * (m : R) ^ α1 = (m : R) ^ (1 / p) := by
          rw [rQ,← rA a]; congr 1; dsimp [α1]; ring
         rw [← this]; ring
  have W : (∑' i, ∫ q, ‖ker (i + j₀) A s q‖ ∂ν2) ≤
   (1 / (1 - (2 : R) ^ (-α2))) * (m : R) ^ (1 / p) := by
   set r := (2 : R) ^ (-α2)
   have D : r < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos y)
   have h8 : r ^ j₀ ≤ (m : R) ^ (-α2) := by
    rw [← rC,← rM z2,u5 (-α2),rM z2,rC]
    exact Gi (cP.mpr b) H.le (neg_nonpos.mpr y.le)
   calc _ ≤ ∑' i : ℕ, (m : R) * r ^ j₀ * r ^ i := G9
         (fun i => ((l (i + j₀)).trans (x3 _ _)).trans_eq (by rw [pow_add]; ring))
         (v.comp_injective (D3 j₀))
         ((summable_geometric_of_lt_one (by positivity) D).mul_left _)
     _ = (m : R) * r ^ j₀ * (1 / (1 - r)) := by
         rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) D,v3]
     _ ≤ (m : R) * (m : R) ^ (-α2) * (1 / (1 - r)) := by gcongr
     _ = (1 / (1 - r)) * (m : R) ^ (1 / p) := by
         have a : (0 : R) < m := cP.mpr b; have T : 1 + -α2 ≠ 0 := by
          have hh : 1 + -α2 = 1 / p := by dsimp [α2]; ring
          rw [hh]; exact (oD.mpr n).ne'
         rw [← Real.rpow_one_add' a.le T, show 1 + -α2 = 1 / p by dsimp [α2]; ring, u5]
  dsimp [Cflat]; linarith
 exact ⟨Cflat,u,C⟩
private lemma de (Q : Type*) [RK Q] {p : R} [Fact (1 ≤ p)] (h6 : 1 < p) (h7 : p < 2) :
 ∃ (Cdn Cup : R), 0 < Cdn ∧ 0 < Cup ∧ ∀ (F : Finset ℕ) (c : ℕ → Q), Sm (fun j => ∫ q, ‖da Q p j F c
  q‖ ∂(unitIntervalMeasure.prod uI)) ∧
  Cdn * ‖∑ k ∈ F, c k • bl Q p k‖ ≤ (∑' j, ∫ q, ‖da Q p j F c q‖ ∂(unitIntervalMeasure.prod uI)) ∧
  (∑' j, ∫ q, ‖da Q p j F c q‖ ∂(unitIntervalMeasure.prod uI)) ≤
   Cup * ‖∑ k ∈ F, c k • bl Q p k‖ := by
 have o : 0 < p := z1.trans h6; have : PM uI := ⟨by simp [unitIntervalMeasure,Real.volume_Ioo]⟩
 let ν2 : Measure (R × R) := unitIntervalMeasure.prod uI; let ker := da Q p
 have kw := db Q p; have u := dc Q p; obtain ⟨Cflat,H,B⟩ := dd Q h6 h7; set Cup : R := Cflat / p
 set Cdn : R := (4 * p * sqrt 3)⁻¹; have M : ∀ (F : Finset ℕ) (c : ℕ → Q), Sm (fun j => ∫ q, ‖ker j
  F c q‖ ∂ν2) ∧
  Cdn * ‖∑ k ∈ F, c k • bl Q p k‖ ≤ (∑' j, ∫ q, ‖ker j F c q‖ ∂ν2) ∧
  (∑' j, ∫ q, ‖ker j F c q‖ ∂ν2) ≤ Cup * ‖∑ k ∈ F, c k • bl Q p k‖ := by
  intro F c; set n := F.card
  let rel : ℕ → ℕ → Prop := fun a b => ‖c b‖ < ‖c a‖ ∨ (‖c b‖ = ‖c a‖ ∧ a ≤ b)
  have : DecidableRel rel := Classical.decRel rel; have : IsTrans ℕ rel := ⟨fun _ _ _ h1 h2 => by
   rcases h1 with h1 | ⟨e1,l1⟩ <;> rcases h2 with h2 | ⟨e2,l2⟩
   · exact Or.inl (h2.trans h1)
   · exact Or.inl (e2 ▸ h1)
   · exact Or.inl (e1.symm ▸ h2)
   · exact Or.inr ⟨e2.trans e1,l1.trans l2⟩⟩
  have : Std.Antisymm rel := ⟨fun _ _ h1 h2 => by
   rcases h1 with h1 | ⟨_,l1⟩ <;> rcases h2 with h2 | ⟨_,l2⟩
   · exact absurd (h1.trans h2) (lt_irrefl _)
   · exact absurd h1 (by simp_all)
   · exact absurd h2 (by simp_all)
   · exact v8 l1 l2⟩
  have : Std.Total rel := ⟨fun a b => by
   rcases lt_trichotomy ‖c a‖ ‖c b‖ with h | h | h
   · exact Or.inr (Or.inl h)
   · exact (le_total a b).imp (fun l => Or.inr ⟨h.symm,l⟩) (fun l => Or.inr ⟨h,l⟩)
   · exact Or.inl (Or.inl h)⟩
  let L : List ℕ := F.sort rel; have z : L.length = n := F.length_sort rel
  have kb : L.Nodup := F.sort_nodup rel; have hG : ∀ k, k ∈ L ↔ k ∈ F := fun k => F.mem_sort rel
  have ho : List.Pairwise rel L := F.pairwise_sort rel
  let idx : Fin n → ℕ := fun r => L.get ⟨r.1,z.symm ▸ r.2⟩
  have y : Function.Injective idx := fun r1 r2 h => Fin.ext
   (Fin.mk.inj ((List.nodup_iff_injective_get.mp kb) h))
  have P : ∀ r1 r2 : Fin n, r1 ≤ r2 → ‖c (idx r2)‖ ≤ ‖c (idx r1)‖ := fun r1 r2 h => by
   rcases C5 h with rfl | G
   · exact v9
   · rcases List.pairwise_iff_get.mp ho ⟨r1.1,z.symm ▸ r1.2⟩ ⟨r2.1, z.symm ▸ r2.2⟩ G
      with hl | ⟨he,_⟩
     · exact hl.le
     · exact he.le
  have D : F = Finset.univ.image idx := by
   ext k; simp only [mB,mU,true_and,← hG k,List.mem_iff_get]
   exact ⟨fun ⟨i,hi⟩ => ⟨⟨i.1,z ▸ i.2⟩, hi⟩, fun ⟨r,hr⟩ => ⟨⟨r.1,z.symm ▸ r.2⟩, hr⟩⟩
  let a : ℕ → R := fun r => if hr : r < n then ‖c (idx ⟨r,hr⟩)‖ else 0
  have e : Antitone a := fun r1 r2 h => by
   dsimp [a]; by_cases h2 : r2 < n
   · have h1 : r1 < n := lX h h2
     rw [x7 h1,x7 h2]; exact P ⟨r1,h1⟩ ⟨r2,h2⟩ h
   · rw [dif_neg h2]; split_ifs; exacts [nN _, v9]
  let ph : ℕ → Q := fun k => if c k = 0 then 1 else (‖c k‖ : Q)⁻¹ * c k
  have T : ∀ k, ‖ph k‖ = 1 := fun k => by
   dsimp [ph]; split_ifs with h
   · simp
   · rw [y1,norm_inv,rO,abs_norm,H7 (norm_ne_zero_iff.mpr h)]
  have ke : ∀ k, c k = (‖c k‖ : Q) * ph k := fun k => by
   dsimp [ph]; split_ifs with h
   · simp [h]
   · rw [← u4,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr h),u1]
  let pref : ℕ → Finset ℕ := fun r => (Finset.univ.filter fun i : Fin n => i.1 ≤ r).image idx
  have v : ∀ r < n, (pref r).card = r + 1 := fun r hr => by
   rw [cJ _ y]; exact Finset.card_bij (fun (i : Fin n) _ => i.1)
    (fun i hi => mF.mpr (Nat.lt_succ_of_le (mH.mp hi).2))
    (fun _ _ _ _ h => Fin.ext h)
    (fun k hk => ⟨⟨k,(mF.mp hk).trans_le hr⟩, mH.mpr ⟨mU _,Nat.lt_succ_iff.mp (mF.mp hk)⟩, rfl⟩)
     |>.trans (B0 _)
  set xF : be Q p := ∑ k ∈ F, c k • bl Q p k; have A : ‖xF‖ =
   p * ∑ r ∈ Finset.range n, (a r - a (r + 1)) * ((r + 1 : ℕ) : R) ^ (1 / p) := by
   have kv : ∀ r : Fin n, ‖c (idx r)‖ = ∑ m ∈ Finset.Ico r.1 n, (a m - a (m + 1)) := fun r => by
    have ht : ∀ K, r.1 ≤ K → (∑ m ∈ Finset.Ico r.1 K, (a m - a (m + 1))) = a r.1 - a K := by
     intro K hK; induction K, hK using Nat.le_induction with
     | base => simp
     | succ m hm ih => rw [Gn hm,ih]; ring
    rw [ht n r.2.le]; simp [a,r.2]
   have C : ∀ k, ‖(xF.1 : ℕ → Q) k‖ = if k ∈ F then ‖c k‖ else 0 := fun k => by
    simp only [xF,bo,bp,bm,qM]; by_cases hk : k ∈ F
    · rw [x5 hk, sE k (fun m _ kE => by simp [show k ≠ m from kE.symm])
       (fun h => absurd hk h)]; simp
    · rw [x6 hk, sZ fun m hm => by simp [show k ≠ m from fun h => hk (h ▸ hm)], y2]
   have hD : ∀ r < n, ∀ s ∈ Ioo (a (r + 1)) (a r), Measure.count
    {k : ℕ | ofReal s < (‖(xF.1 : ℕ → Q) k‖₊ : R8)} = ((r + 1 : ℕ) : R8) := fun r hr s hs => by
    have ku : {k : ℕ | ofReal s < (‖(xF.1 : ℕ → Q) k‖₊ : R8)} = (pref r : Set ℕ) := by
     ext k; simp only [pM, ← oC, x0, C, pref, Finset.coe_image, Finset.coe_filter, mU, true_and,
      mem_image]
     have V : 0 < s := (show 0 ≤ a (r + 1) by dsimp [a]; split_ifs <;>
      positivity).trans_lt hs.1
     rw [oK V.le]; by_cases hk : k ∈ F
     · have km := hk; rw [D] at km
       obtain ⟨i,_,rfl⟩ := mB.mp km; rw [x5 hk]
       refine ⟨fun G => ⟨i,E4.mp fun h8 => not_le.mpr hs.1 ?_,rfl⟩, fun ⟨j,hj,ky⟩ => by
         cases y ky
         exact hs.2.trans_le (by simpa [a,hr] using e hj)⟩
       exact G.le.trans (by simpa [a,i.2] using e (Gq h8))
     · rw [x6 hk]
       exact ⟨fun h => absurd h (E4.mpr V.le), fun ⟨i,_,hi⟩ => False.elim (hk (hi ▸ D ▸ mE idx
         (mU i)))⟩
    rw [ku,cS,v r hr]
   have U : volume (Ioi (0 : R) \
    ((⋃ r ∈ Finset.range n, Ioo (a (r + 1)) (a r)) ∪ Ioi (a 0))) = 0 := by
    refine mA (t := ↑((Finset.range (n + 1)).image a)) (fun s hs => ?_)
     ((Finset.finite_toSet _).measure_zero volume)
    have hW : 0 < s := hs.1; have k6 : ¬ ((∃ r < n, a (r + 1) < s ∧ s < a r) ∨ a 0 < s) := by
     simpa only [mem_union,uM,mF,mem_Ioo,mem_Ioi,exists_prop] using hs.2
    have kn : s ≤ a 0 := E4.mp fun h => k6 (Or.inr h)
    have Z : ∀ r < n, ¬ (a (r + 1) < s ∧ s < a r) := fun r hr h => k6 (Or.inl ⟨r, hr, h⟩)
    have k1 : ∀ d ≤ n, s ≤ a (n - d) → ∃ m ≤ n, s = a m := by
     intro d; induction d with
     | zero =>
      intro _ kz; have ko : a n = 0 := by simp [a]
      exact absurd (kz.trans_eq ko) (not_le.mpr hW)
     | succ d ih =>
      intro hd kD; rcases C5 kD with rfl | G
      · exact ⟨n - (d + 1),Nat.sub_le _ _,rfl⟩
      · have hr : n - (d + 1) < n := by omega
        have kc : n - (d + 1) + 1 = n - d := by omega
        exact ih (Nat.le_of_succ_le hd)
         (E4.mp fun hg => Z (n - (d + 1)) hr ⟨kc ▸ hg,G⟩)
    obtain ⟨m,hm,rfl⟩ := k1 n v9 (by simpa using kn)
    exact Finset.mem_coe.mpr (mE a (mF.mpr (Nat.lt_succ_of_le hm)))
   have kj : (Finset.range n : Set ℕ).PairwiseDisjoint fun r => Ioo (a (r + 1)) (a r) :=
    fun r1 _ r2 _ kg => by
     rcases lt_or_gt_of_ne kg with G | h8
     · exact dL.mpr fun s h1 h2 => E4.mpr (e G) (h1.1.trans h2.2)
     · exact dL.mpr fun s h1 h2 => E4.mpr (e h8) (h2.1.trans h1.2)
   have N : ∀ s ∈ Ioi (a 0),
    Measure.count {k : ℕ | ofReal s < (‖(xF.1 : ℕ → Q) k‖₊ : R8)} ^ (1 / p) = 0 :=
    fun s hs => by
     have hW : 0 < s := (show 0 ≤ a 0 by dsimp [a]; split_ifs <;> positivity).trans_lt hs
     have kG : {k : ℕ | ofReal s < (‖(xF.1 : ℕ → Q) k‖₊ : R8)} = ∅ := by
      ext k; simp only [pM,← oC,x0,C,oK hW.le,mem_empty_iff_false,iff_false,E4]
      split_ifs with hk
      · obtain ⟨i,_,rfl⟩ := mB.mp (D ▸ hk)
        have kA : ‖c (idx i)‖ ≤ a 0 := by
         have h0 : 0 < n := Nat.zero_lt_of_lt i.2
         simpa only [a,x7 i.2,x7 h0] using e (Nat.zero_le i.1)
        exact kA.trans hs.le
      · exact hW.le
     rw [kG,mX,ENNReal.zero_rpow_of_pos (oD.mpr o)]
   rw [LS.nd,ar Measure.count o]
   have k4 : (⋃ r ∈ Finset.range n, Ioo (a (r + 1)) (a r)) ∪ Ioi (a 0) ⊆ Ioi 0 := by
    rintro s (hs | hs)
    · simp only [uM] at hs; obtain ⟨r,_,kf⟩ := hs
      exact mem_Ioi.mpr ((show 0 ≤ a (r + 1) by dsimp [a]; split_ifs <;> positivity).trans_lt
       kf.1)
    · exact mem_Ioi.mpr ((show 0 ≤ a 0 by dsimp [a]; split_ifs <;> positivity).trans_lt hs)
   have kB : (∫⁻ s in Ioi (0 : R), Measure.count {k : ℕ | ofReal s < (‖(xF.1 : ℕ → Q) k‖₊ : R8)} ^
    (1 / p)) =
    ofReal (∑ r ∈ Finset.range n, (a r - a (r + 1)) * ((r + 1 : ℕ) : R) ^ (1 / p)) := by
    let Uset : Set R := (⋃ r ∈ Finset.range n, Ioo (a (r + 1)) (a r)) ∪ Ioi (a 0)
    have hh : ∀ᵐ s ∂volume, s ∉ Ioi (0 : R) \ Uset :=
     ae_iff.mpr (by convert U using 2; ext; exact Classical.not_not)
    have kp : Uset =ᵐ[volume] Ioi (0 : R) := eventuallyEq_set.mpr (hh.mono fun s hs =>
      ⟨fun h => k4 h, fun h => by_contra fun hn => hs ⟨h,hn⟩⟩)
    have h9 : Disjoint (⋃ r ∈ Finset.range n, Ioo (a (r + 1)) (a r)) (Ioi (a 0)) :=
     dL.mpr fun s hs h8 => by
      simp only [uM] at hs; obtain ⟨r,_,kf⟩ := hs
      exact E4.mpr (kf.2.le.trans (e (Nat.zero_le r))) h8
    let gS : R → R8 := fun s => Measure.count {k : ℕ | ofReal s < (‖(xF.1 : ℕ → Q) k‖₊ : R8)} ^
     (1 / p)
    change (∫⁻ s in Ioi (0 : R), gS s) = _; have kd : (∫⁻ s in Ioi (a 0), gS s) = 0 :=
     (lG mG (g := fun _ => (0 : R8)) N).trans lintegral_zero
    have kC : (∫⁻ s in Uset, gS s) = ∫⁻ s in ⋃ r ∈ Finset.range n, Ioo (a (r + 1)) (a r), gS s :=
     (lintegral_union mG h9).trans (by rw [kd]; exact u0 _)
    rw [← Measure.restrict_congr_set kp,kC,G7 kj (fun _ _ => mO),
     q0 fun r _ => gN (I3.mpr (e (Ge r))) (by positivity)]
    refine sC rfl fun r hr => ?_
    have kF := mF.mp hr
    refine (lG mO (g := fun _ => ((r + 1 : ℕ) : R8) ^ (1 / p)) fun s hs => ?_).trans ?_
    · exact x8 (· ^ (1 / p)) (hD r kF s hs)
    · rw [lK,vO,u5,oM (I3.mpr (e (Ge r))),← oW (cA (r + 1)) (by positivity),oN]
   rw [kB, ← oM o.le, tO (gN o.le (sG fun r _ =>
     gN (I3.mpr (e (Ge r))) (by positivity)))]
  have Y : ∀ j q, ker j F c q = ∑ r ∈ Finset.range n,
   ((a r - a (r + 1) : R) : Q) * ker j (pref r) ph q := fun j q => by
   dsimp [ker,da]; simp_rw [← u4,u5 _ (((2 : R) ^ ((j : R) / p) : R) : Q),u4,← sM]; congr 1
   rw [D,B6 fun _ _ _ _ h => y h]; simp_rw [sM,pref,B6 fun _ _ _ _ h => y h]
   have W : ∀ i : Fin n, (‖c (idx i)‖ : Q) =
    ∑ r ∈ Finset.range n, if i.1 ≤ r then ((a r - a (r + 1) : R) : Q) else 0 := fun i => by
    have : (∑ r ∈ Finset.range n, if i.1 ≤ r then a r - a (r + 1) else 0) = a i.1 - a n := by
     have kc : (Finset.range n).filter (fun r => i.1 ≤ r) = Finset.Ico i.1 n := by
      ext r; simp [Finset.mem_Ico,and_comm]
     rw [← I1,kc]
     have hK : ∀ K, i.1 ≤ K → (∑ r ∈ Finset.Ico i.1 K, (a r - a (r + 1))) = a i.1 - a K := by
      intro K hK; induction K, hK using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Gn hm,ih]; ring
     exact hK n i.2.le
    have kk : ∀ S : Finset ℕ, ∀ f : ℕ → R, ((∑ r ∈ S, f r : R) : Q) = ∑ r ∈ S, (f r : Q) :=
     fun S f => by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S hx ih => simp [Finset.sum_insert hx,ih]
    have kh : ‖c (idx i)‖ = a i.1 - a n := by simp [a,i.2]
    rw [kh,← this,kk]; exact sC rfl fun r _ => by split_ifs <;> simp
   trans ∑ r ∈ Finset.range n, ∑ i : Fin n, if i.1 ≤ r then ((a r - a (r + 1) : R) : Q) *
     ((if c4 j (idx i) q.1 = true then 1 else 0) * (bD Q (c1 (idx i) q.2) * ph (idx i))) else 0
   · rw [B8]; refine sC rfl fun i _ => ?_
     conv_lhs => rw [ke (idx i)]
     rw [W i,sN,sM,sM]; exact sC rfl fun r _ => by split_ifs <;> ring
   · exact sC rfl fun r _ => by rw [I1]
  have E : ∀ j, ∫ q, ‖ker j F c q‖ ∂ν2 ≤
   ∑ r ∈ Finset.range n, (a r - a (r + 1)) * ∫ q, ‖ker j (pref r) ph q‖ ∂ν2 := fun j => by
   calc ∫ q, ‖ker j F c q‖ ∂ν2
     ≤ ∫ q, (∑ r ∈ Finset.range n, (a r - a (r + 1)) * ‖ker j (pref r) ph q‖) ∂ν2 := y7
         (u j F c).norm (F8 _ fun r _ => (u j (pref r) ph).norm.const_mul _) fun q => by
           rw [Y j q]; exact (nS _ _).trans (sL fun r _ => by
            rw [y1,rO,aN (I3.mpr (e (Ge r)))])
     _ = _ := by
         rw [iJ _ fun r _ => (u j (pref r) ph).norm.const_mul _]; exact sC rfl fun _ _ => iK _ _
  have k5 : Sm fun j => ∑ r ∈ Finset.range n, (a r - a (r + 1)) * ∫ q, ‖ker j (pref r) ph q‖ ∂ν2 :=
   summable_sum fun r _ => (B (pref r) ph (fun k _ => T k)).1.mul_left _
  have O : Sm fun j => ∫ q, ‖ker j F c q‖ ∂ν2 := Summable.of_nonneg_of_le
   (fun _ => y6 fun _ => nN _) E k5
  have k1 : (∑' j, ∫ q, ‖ker j F c q‖ ∂ν2) ≤ Cup * ‖xF‖ := by
   calc _ ≤ ∑' j, ∑ r ∈ Finset.range n, (a r - a (r + 1)) * ∫ q, ‖ker j (pref r) ph q‖ ∂ν2 :=
         G9 E O k5
     _ = ∑ r ∈ Finset.range n, (a r - a (r + 1)) * ∑' j, ∫ q, ‖ker j (pref r) ph q‖ ∂ν2 := by
         rw [Summable.tsum_finsetSum fun r _ => (B (pref r) ph (fun k _ => T k)).1.mul_left _]
         exact sC rfl fun _ _ => tsum_mul_left
     _ ≤ ∑ r ∈ Finset.range n, (a r - a (r + 1)) * (Cflat * ((r + 1 : ℕ) : R) ^ (1 / p)) :=
         sL fun r hr => gL (by simpa [v r (mF.mp hr)] using (B (pref r) ph (fun k _ => T k)).2)
          (I3.mpr (e (Ge r)))
     _ = Cup * ‖xF‖ := by
         dsimp [Cup]; rw [A, show Cflat / p * (p * ∑ r ∈ Finset.range n, (a r - a (r + 1)) *
          ((r + 1 : ℕ) : R) ^ (1 / p)) = Cflat * ∑ r ∈ Finset.range n,
          (a r - a (r + 1)) * ((r + 1 : ℕ) : R) ^ (1 / p) by
          have := o.ne'; field_simp,
          sM]; exact sC rfl fun _ _ => by ring
  have ki : ∀ j : ℕ, 2 ^ j ≤ n → (2 * sqrt 3)⁻¹ * (2 : R) ^ ((j : R) / p) * a (2 ^ j - 1) ≤
    ∫ q, ‖ker j F c q‖ ∂ν2 := fun j hj => by
   have G : 2 ^ j - 1 < n := by have := Nat.one_le_two_pow (n := j); omega
   set Aj := pref (2 ^ j - 1); have ka : Aj.card = 2 ^ j := by
    rw [v _ G]; have := Nat.one_le_two_pow (n := j); omega
   set Uj : Set R := {w : R | ∃ k ∈ Aj, c4 j k w = true}; have k7 : MT Uj := by
    rw [show Uj = ⋃ k ∈ Aj, {w | c4 j k w = true} by ext; simp [Uj]]
    exact Finset.measurableSet_biUnion Aj fun k _ => (c6 j k) (j7 true)
   rw [integral_prod _ (u j F c).norm]; have hO : ∀ w ∈ Uj, (sqrt 3)⁻¹ * (2 : R) ^ ((j : R) / p) * a
    (2 ^ j - 1) ≤ ∫ t, ‖ker j F c (w, t)‖ ∂uI := fun w hω => by
    obtain ⟨k0,X,kt⟩ := hω; have kq : k0 ∈ F := by
     obtain ⟨i,_,rfl⟩ := mB.mp X; rw [D]; exact mE idx (mU i)
    have hI : a (2 ^ j - 1) ≤ ‖c k0‖ := by
     obtain ⟨i,hi,rfl⟩ := mB.mp X; simpa [a,G,i.2] using e (mH.mp hi).2
    have k8 : ∫ t, ‖ker j F c (w, t)‖ ∂uI = (2 : R) ^ ((j : R) / p) * ∫ t, ‖∑ k ∈ F, bD Q (c1 k t) *
      ((if c4 j k w = true then (1 : Q) else 0) * c k)‖ ∂uI := by
     rw [← iK]; congr 1; ext t; dsimp only [ker,da]; rw [y1,rO,aP (by positivity)]
     exact x8 (_ * ·) (x8 norm (sC rfl fun _ _ => by ring))
    rw [k8, show (sqrt 3)⁻¹ * (2 : R) ^ ((j : R) / p) * a (2 ^ j - 1) =
     (2 : R) ^ ((j : R) / p) * ((sqrt 3)⁻¹ * a (2 ^ j - 1)) by ring]
    refine gL (le_trans ?_ (c9 Q F _)) (by positivity)
    refine gL ?_ (by positivity)
    rw [← sqrt_sq (show 0 ≤ a (2 ^ j - 1) by dsimp only [a]; split_ifs; positivity)]
    refine A1 ((A4 (by dsimp only [a]; split_ifs; positivity)
     hI 2).trans ?_)
    simpa [kt] using sO (f := fun k => ‖(if c4 j k w = true then (1 : Q) else 0) * c k‖ ^ 2)
     (fun _ _ => v7 _) kq
   calc (2 * sqrt 3)⁻¹ * (2 : R) ^ ((j : R) / p) * a (2 ^ j - 1)
     ≤ (uI Uj).toReal * ((sqrt 3)⁻¹ * (2 : R) ^ ((j : R) / p) * a (2 ^ j - 1)) := by
         have := gR (c8 j Aj ka) (show 0 ≤ (sqrt 3)⁻¹ * (2 : R) ^ ((j : R) / p) * a (2 ^ j - 1) by
           refine gN (by positivity) ?_; dsimp only [a]; split_ifs; positivity)
         linarith [show (1 / 2 : R) * ((sqrt 3)⁻¹ * (2 : R) ^ ((j : R) / p) * a (2 ^ j - 1)) =
          (2 * sqrt 3)⁻¹ * (2 : R) ^ ((j : R) / p) * a (2 ^ j - 1)
          by ring]
     _ = ∫ w, Uj.indicator (fun _ => (sqrt 3)⁻¹ * (2 : R) ^ ((j : R) / p) * a (2 ^ j - 1)) w
         ∂uI := by
         rw [y8 _ k7,qM,Measure.real]
     _ ≤ _ := y7 ((y0 (mT _ _)).integrable_indicator k7)
         (u j F c).norm.integral_prod_left fun w => by
          by_cases h : w ∈ Uj
          · rw [iM h _]; exact hO w h
          · rw [F7 h _]; exact y6 fun _ => nN _
  have kl : Cdn * ‖xF‖ ≤ ∑' j, ∫ q, ‖ker j F c q‖ ∂ν2 := by
   rcases Nat.eq_zero_or_pos n with kx | k3
   · rw [A,kx,Finset.range_zero,sY,u3,u3]
     exact tsum_nonneg fun _ => y6 fun _ => nN _
   have hY : (∑ r ∈ Finset.range n, (a r - a (r + 1)) * ((r + 1 : ℕ) : R) ^ (1 / p)) =
    ∑ r ∈ Finset.range n, a r * (((r + 1 : ℕ) : R) ^ (1 / p) - (r : R) ^ (1 / p)) := by
    have ht : ∀ K, (∑ r ∈ Finset.range K, (a r - a (r + 1)) * ((r + 1 : ℕ) : R) ^ (1 / p)) =
     (∑ r ∈ Finset.range K, a r * (((r + 1 : ℕ) : R) ^ (1 / p) - (r : R) ^ (1 / p))) -
      a K * (K : R) ^ (1 / p) := fun K => by
     induction K with
     | zero =>
      rw [Finset.range_zero,sY,sY,Nat.cast_zero,Real.zero_rpow (oD.mpr o).ne',u3,v1]
     | succ k ih => rw [sR,sR,ih]; push_cast; ring
    rw [ht n]; simp [a]
   set J := Nat.log 2 n + 1
   have hJ : n ≤ 2 ^ J - 1 := Nat.le_sub_one_of_lt (Nat.lt_pow_succ_log_self one_lt_two n)
   have k9 : (∑ r ∈ Finset.range n, a r * (((r + 1 : ℕ) : R) ^ (1 / p) - (r : R) ^ (1 / p))) ≤
    2 * ∑ j ∈ Finset.range J, (2 : R) ^ ((j : R) / p) * a (2 ^ j - 1) := by
    have ks : (∑ r ∈ Finset.range n, a r * (((r + 1 : ℕ) : R) ^ (1 / p) - (r : R) ^ (1 / p))) ≤
     ∑ r ∈ Finset.range (2 ^ J - 1), a r * (((r + 1 : ℕ) : R) ^ (1 / p) - (r : R) ^ (1 / p)) :=
     B7 (Finset.range_mono hJ) fun r _ _ => gN (by dsimp [a]; split_ifs <;> positivity)
       (I3.mpr (rL (cA r) (Nat.cast_le.mpr (Ge r)) (oD.mpr o).le))
    have kr : ∀ K, (∑ r ∈ Finset.range (2 ^ K - 1), a r *
     (((r + 1 : ℕ) : R) ^ (1 / p) - (r : R) ^ (1 / p))) ≤
     2 * ∑ j ∈ Finset.range K, (2 : R) ^ ((j : R) / p) * a (2 ^ j - 1) := fun K => by
     induction K with
     | zero => simp
     | succ k ih =>
      have kK : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have k2 : 2 ^ k - 1 ≤ 2 ^ (k + 1) - 1 := by rw [pow_succ]; omega
      rw [← B9 _ k2,sR,mul_add]; refine u9 ih ?_
      have W : (∑ r ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1),
       (((r + 1 : ℕ) : R) ^ (1 / p) - (r : R) ^ (1 / p))) =
       (((2 ^ (k + 1) - 1 : ℕ) : R) ^ (1 / p) - ((2 ^ k - 1 : ℕ) : R) ^ (1 / p)) := by
       have hM : ∀ m, 2 ^ k - 1 ≤ m → (∑ r ∈ Finset.Ico (2 ^ k - 1) m,
        (((r + 1 : ℕ) : R) ^ (1 / p) - (r : R) ^ (1 / p))) =
        (m : R) ^ (1 / p) - ((2 ^ k - 1 : ℕ) : R) ^ (1 / p) := fun m hm => by
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ l hl ih' => rw [Gn hl,ih']; ring
       exact hM _ k2
      have kH : ((2 ^ (k + 1) - 1 : ℕ) : R) ^ (1 / p) ≤ 2 * (2 : R) ^ ((k : R) / p) := by
       calc _ ≤ ((2 ^ (k + 1) : ℕ) : R) ^ (1 / p) := rL (cA _) (by exact_mod_cast Nat.sub_le _ 1)
              (by positivity)
         _ = (2 : R) ^ (1 / p) * (2 : R) ^ ((k : R) / p) := by
             rw [Go, Gp, ← rC, ← rM z2, Nat.cast_succ, add_mul, mul_one_div,
              u1,
              rA zero_lt_two, u5]
         _ ≤ 2 * (2 : R) ^ ((k : R) / p) := gR
             ((rE one_le_two ((v5 o).mpr h6.le)).trans_eq (j9 2))
             (by positivity)
      calc _ ≤ ∑ r ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1),
            a (2 ^ k - 1) * (((r + 1 : ℕ) : R) ^ (1 / p) - (r : R) ^ (1 / p)) :=
            sL fun r hr => gR (e (mJ.mp hr).1)
             (I3.mpr (rL (cA r) (by exact_mod_cast Ge r) (by positivity)))
        _ = a (2 ^ k - 1) * (((2 ^ (k + 1) - 1 : ℕ) : R) ^ (1 / p) -
            ((2 ^ k - 1 : ℕ) : R) ^ (1 / p)) := by rw [← sM,W]
        _ ≤ a (2 ^ k - 1) * (2 * (2 : R) ^ ((k : R) / p)) := by
            have kI : (0 : R) ≤ ((2 ^ k - 1 : ℕ) : R) ^ (1 / p) := rP (cA _) _
            exact gL (by linarith)
             (by dsimp [a]; split_ifs <;> positivity)
        _ = _ := by ring
    exact ks.trans (kr J)
   calc Cdn * ‖xF‖
     ≤ Cdn * (2 * p * ∑ j ∈ Finset.range J, (2 : R) ^ ((j : R) / p) * a (2 ^ j - 1)) := by
         rw [A,hY]; have kJ := gL k9 o.le; exact gL (by linarith) (by positivity)
     _ = ∑ j ∈ Finset.range J, (2 * sqrt 3)⁻¹ * (2 : R) ^ ((j : R) / p) * a (2 ^ j - 1) := by
         dsimp [Cdn]; rw [← u4,sM]; refine sC rfl fun j _ => ?_
         have : (4 * p * sqrt 3)⁻¹ * (2 * p) = (2 * sqrt 3)⁻¹ := by field_simp; ring
         rw [this,u4]
     _ ≤ ∑ j ∈ Finset.range J, ∫ q, ‖ker j F c q‖ ∂ν2 := sL fun j hj => ki j
         (Nat.pow_le_of_le_log k3.ne' (Nat.lt_succ_iff.mp (mF.mp hj)))
     _ ≤ _ := O.sum_le_tsum _ fun _ _ => y6 fun _ => nN _
  exact ⟨O,kl,k1⟩
 exact ⟨Cdn,Cup,by positivity,v4 H o,M⟩
private lemma df (Q : Type*) [RK Q] {p : R} [Fact (1 ≤ p)] (h6 : 1 < p) (x : be Q p) :
 Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, (x.1 : ℕ → Q) k • bl Q p k) atTop (𝓝 x) := by
 have a : 0 < p := z1.trans h6; let tr : ℕ → be Q p → be Q p := fun K y => ∑ k ∈ Finset.range K,
  (y.1 : ℕ → Q) k • bl Q p k
 change Tendsto (fun K => tr K x) atTop (𝓝 x); have v : ∀ K, ‖tr K x - x‖ = (eN Measure.count p 1
  ((Ici K).indicator (x.1 : ℕ → Q))).toReal := fun K => by
  rw [y4,LS.nd]; congr 1; refine ak p 1 (aA _ fun n => ?_)
  rw [show (x - tr K x).1 = x.1 - (tr K x).1 from (v2 _ _).symm, bg (Gh _ _) n,
   Pi.sub_apply]
  simp only [tr,bo,bp,bm,qM]; by_cases hn : n < K
  · rw [sE n (fun k _ h => by simp [Ne.symm h])
     (fun h => absurd (mF.mpr hn) h),
     F7 (s := Ici K) (not_le.mpr hn) _]; simp
  · rw [sZ fun k hk => by
     have := mF.mp hk; simp [show n ≠ k by omega],
     iM (s := Ici K) (E4.mp hn) _, v1]
 rw [tendsto_iff_norm_sub_tendsto_zero]; simp_rw [v]; have w : IntegrableOn (fun s : R =>
  (Measure.count {n : ℕ | ofReal s < (‖(x.1 : ℕ → Q) n‖₊ : R8)} ^
   (1 / p)).toReal) (Ioi 0) volume := by
  have o := x.2; rw [ar Measure.count a] at o
  have d : (∫⁻ s in Ioi (0 : R), Measure.count {n : ℕ | ofReal s <
   (‖(x.1 : ℕ → Q) n‖₊ : R8)} ^ (1 / p)) < ⊤ :=
   lt_top_iff_ne_top.mpr fun ht => o.ne (by rw [ht,G4 (oP.mpr a).ne'])
  have j : Antitone fun s : R =>
   Measure.count {n : ℕ | ofReal s < (‖(x.1 : ℕ → Q) n‖₊ : R8)} ^ (1 / p) :=
   fun _ _ h => eR (mM fun _ hn => pM.mpr (lX (oL h) (pM.mp hn))) (by positivity)
  refine ⟨j.measurable.ennreal_toReal.aestronglyMeasurable,?_⟩
  rw [fB]; exact lX (lM fun s => by rw [Real.enorm_of_nonneg tN]; exact ENNReal.ofReal_toReal_le) d
 have D : ∀ g : ℕ → Q, Mb fun s : R =>
  Measure.count {n : ℕ | ofReal s < (‖g n‖₊ : R8)} ^ (1 / p) := fun g =>
  Antitone.measurable fun (_ _ : R) h => eR (mM fun _ (hn : ofReal _ < _) => lX (oL h) hn)
    (oD.mpr a).le
 have c : ∀ {s : R}, 0 < s →
  Measure.count {n : ℕ | ofReal s < (‖(x.1 : ℕ → Q) n‖₊ : R8)} ^ (1 / p) ≠ ⊤ :=
  fun l ht => x.2.ne <| top_unique <| by
   have hm := au Measure.count a (x.1 : ℕ → Q) l
   rwa [ht,G4 (oP.mpr (u7 a l)).ne'] at hm
 have t : Tendsto (fun K : ℕ => p * ∫ s in Ioi (0 : R), (Measure.count {n : ℕ | ofReal s <
   (‖(Ici K).indicator (x.1 : ℕ → Q) n‖₊ : R8)} ^ (1 / p)).toReal) atTop (𝓝 0) := by
  have A : Tendsto (fun K : ℕ => ∫ s in Ioi (0 : R), (Measure.count {n : ℕ | ofReal s <
    (‖(Ici K).indicator (x.1 : ℕ → Q) n‖₊ : R8)} ^ (1 / p)).toReal) atTop
   (𝓝 (∫ _ in Ioi (0 : R), (0 : R))) :=
   tendsto_integral_of_dominated_convergence (fun s : R => (Measure.count {n : ℕ | ofReal s <
     (‖(x.1 : ℕ → Q) n‖₊ : R8)} ^ (1 / p)).toReal)
    (fun K => (D _).ennreal_toReal.aestronglyMeasurable)
    w (fun K => (aR mG).mono fun s (hs : 0 < s) => by
     rw [rN tN]; exact tM (c hs) (eR
      (mM fun n (hn : ofReal s < _) => lY hn (ENNReal.coe_le_coe.mpr (C1 (x.1 : ℕ → Q) n)))
      (oD.mpr a).le))
   ((aR mG).mono fun s hs => by
    have b : {n : ℕ | ofReal s < (‖(x.1 : ℕ → Q) n‖₊ : R8)}.Finite := by
     by_contra q
     have e : Measure.count {n : ℕ | ofReal s < (‖(x.1 : ℕ → Q) n‖₊ : R8)} ≠ ⊤ := fun ht =>
      c hs (by rw [ht,G5 (oD.mpr a)])
     refine e (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_)
     obtain ⟨G,B,z⟩ := Set.Infinite.exists_subset_card_eq q (⌈(r : R)⌉₊ + 1)
     calc (r : R8) ≤ (⌈(r : R)⌉₊ : R8) := by exact_mod_cast Nat.le_ceil (r : R)
       _ ≤ ((G.card : ℕ) : R8) := by rw [z]; exact_mod_cast Ge _
       _ = Measure.count (G : Set ℕ) := (cS G).symm
       _ ≤ _ := mM B
    set K0 := b.toFinset.sup id + 1
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K0,fun K hK => ?_⟩)
    have C : {n : ℕ | ofReal s < (‖(Ici K).indicator (x.1 : ℕ → Q) n‖₊ : R8)} = ∅ := by
     ext n; simp only [pM,mem_empty_iff_false,iff_false,E4]
     by_cases hn : K ≤ n
     · rw [iM (s := Ici K) hn _]; by_contra d
       have : n ≤ b.toFinset.sup id := Gf (f := id) (b.mem_toFinset.mpr (not_le.mp d))
       omega
     · have l : 0 < s := hs
       rw [F7 (s := Ici K) hn _]; simp
    dsimp only; rw [C,mX,ENNReal.zero_rpow_of_pos (oD.mpr a),Gb])
  simpa only [integral_zero,u3] using A.const_mul p
 refine t.congr' (eventually_atTop.mpr ⟨0,fun K _ => ?_⟩)
 have m : eN Measure.count p 1 ((Ici K).indicator (x.1 : ℕ → Q)) < ⊤ := lX (al p (aA _ fun n =>
   C1 (x.1 : ℕ → Q) n)) x.2
 simp_rw [ar Measure.count a]; have u : (∫⁻ s in Ioi (0 : R), Measure.count {n : ℕ | ofReal s <
  (‖(Ici K).indicator (x.1 : ℕ → Q) n‖₊ : R8)} ^ (1 / p)) ≠ ⊤ := fun ht =>
  m.ne (by
   rw [ar Measure.count a,ht,G4 (oP.mpr a).ne'])
 have i : Mb fun s : R => Measure.count {n : ℕ | ofReal s <
  (‖(Ici K).indicator (x.1 : ℕ → Q) n‖₊ : R8)} ^ (1 / p) :=
  Antitone.measurable fun (_ _ : R) h => eR (mM fun _ hn => lX (oL h) hn) (oD.mpr a).le
 rw [tU,tO a.le]; exact x8 (p * ·) (integral_toReal i.aemeasurable (ae_lt_top' i.aemeasurable u))
private lemma dg (Q : Type*) [RK Q] {p : R} (h6 : 1 < p) (h7 : p < 2) :
 haveI : Fact (1 ≤ p) := ⟨h6.le⟩
 IE Q (be Q p) (Lp Q 1 uI) := by
 have : Fact (1 ≤ p) := ⟨h6.le⟩; have T : 0 < p := z1.trans h6
 have : PM uI := ⟨by simp [unitIntervalMeasure,Real.volume_Ioo]⟩
 let geom : Measure ℕ := Measure.count.withDensity fun j => ((2 : R8)⁻¹) ^ (j + 1)
 have D : PM geom := ⟨by
  dsimp [geom]; rw [withDensity_apply _ MeasurableSet.univ,Gt,lintegral_count]
  simp_rw [pow_succ',eS,ENNReal.tsum_geometric]; have U : (1 : R8) - 2⁻¹ = 2⁻¹ :=
   ENNReal.sub_eq_of_eq_add (by norm_num)
    (by simpa [div_eq_mul_inv] using (ENNReal.add_halves 1).symm)
  rw [U,Gs (by norm_num) (by norm_num)]⟩
 let ν2 : Measure (R × R) := unitIntervalMeasure.prod uI
 let r : Measure (ℕ × R × R) := geom.prod ν2; let ker := da Q p
 have u := db Q p; obtain ⟨Cdn,Cup,J,A,o⟩ := de Q h6 h7
 have w := dc Q p; have g : ∀ K (x : be Q p), Mb fun z : ℕ × R × R =>
  (((2 : R) ^ (z.1 + 1) : R) : Q) * ker z.1 (Finset.range K) (x.1 : ℕ → Q) z.2 :=
  fun K x => measurable_from_prod_countable_right fun j => by
   dsimp only; exact (u j _ _).const_mul _
 have s : ∀ K (x : be Q p), (∫⁻ z, ‖(((2 : R) ^ (z.1 + 1) : R) : Q) * ker z.1 (Finset.range K)
   (x.1 : ℕ → Q) z.2‖ₑ ∂r) =
  ofReal (∑' j, ∫ q, ‖ker j (Finset.range K) (x.1 : ℕ → Q) q‖ ∂ν2) := fun K x => by
  rw [lintegral_prod _ (g K x).enorm.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ mD mD,
   lintegral_count, j1 (fun _ => y6 fun _ => nN _) (o (Finset.range K) (x.1 : ℕ → Q)).1]
  refine tsum_congr fun j => ?_
  have M : (∫⁻ q, ‖(((2 : R) ^ (j + 1) : R) : Q) * ker j (Finset.range K) (x.1 : ℕ → Q) q‖ₑ ∂ν2) =
   ofReal ((2 : R) ^ (j + 1)) * ∫⁻ q, ofReal ‖ker j (Finset.range K) (x.1 : ℕ → Q) q‖ ∂ν2 := by
   rw [← lJ _ (u j _ _).norm.ennreal_ofReal]; refine lC fun q => ?_
   rw [← ofReal_norm,y1,rO,aP (by positivity : (0 : R) < (2 : R) ^ (j + 1)),oM (by positivity)]
  have h1 : ((2 : R8)⁻¹) ^ (j + 1) * ofReal ((2 : R) ^ (j + 1)) = 1 := by
   rw [G3 z2, ENNReal.ofReal_ofNat, ← mul_pow,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  refine (x8 (((2 : R8)⁻¹) ^ (j + 1) * ·) M).trans ?_
  rw [← u4,h1,u1,lO (w j _ _).norm (aA _ fun _ => nN _)]
 have d : ∀ K (x : be Q p), MemLp (fun z : ℕ × R × R =>
  (((2 : R) ^ (z.1 + 1) : R) : Q) * ker z.1 (Finset.range K) (x.1 : ℕ → Q) z.2) 1 r :=
  fun K x => ⟨(g K x).aestronglyMeasurable, by rw [F3,s K x]; exact G0⟩
 let a : ℕ → be Q p → Lp Q 1 r := fun K x => (d K x).toLp _; have i : ∀ K x, ‖a K x‖ =
  ∑' j, ∫ q, ‖ker j (Finset.range K) (x.1 : ℕ → Q) q‖ ∂ν2 := fun K x => by
  rw [lT,F3,s K x,tO (tsum_nonneg fun _ => y6 fun _ => nN _)]
 have n : ∀ K x y, a K (x + y) = a K x + a K y := fun K x y => by
  have ha := bg (aB x.1 y.1); rw [lE]
  filter_upwards [(d K (x + y)).coeFn_toLp, lB (a K x) (a K y), (d K x).coeFn_toLp,
   (d K y).coeFn_toLp] with z a₁ a₂ a₃ a₄
  rw [a₁,a₂,pA,a₃,a₄]; dsimp [ker,da]
  simp_rw [show ∀ k, ((x + y).1 : ℕ → Q) k = (x.1 : ℕ → Q) k + (y.1 : ℕ → Q) k from ha, mul_add, sA,
   mul_add]
 have t : ∀ K (c : Q) x, a K (c • x) = c • a K x := fun K c x => by
  have hs := bg (aS c x.1); rw [lE]
  filter_upwards [(d K (c • x)).coeFn_toLp, lS c (a K x), (d K x).coeFn_toLp] with z a₁ a₂ a₃
  rw [a₁,a₂,pS,a₃,qM]; dsimp [ker,da]
  simp_rw [show ∀ k,((c • x).1 : ℕ → Q) k = c * (x.1 : ℕ → Q) k from hs,sM]
  exact sC rfl fun k _ => by ring
 let tr : ℕ → be Q p → be Q p := fun K x => ∑ k ∈ Finset.range K, (x.1 : ℕ → Q) k • bl Q p k
 have l : ∀ x : be Q p, Tendsto (fun K => tr K x) atTop (𝓝 x) := df Q h6
 have f : ∀ {K1 K2 : ℕ} (h : K1 ≤ K2) (x : be Q p), Cdn * ‖tr K2 x - tr K1 x‖ ≤ ‖a K2 x - a K1 x‖ ∧
  ‖a K2 x - a K1 x‖ ≤ Cup * ‖tr K2 x - tr K1 x‖ := by
  intro K1 K2 h x; have B : a K2 x - a K1 x = a K2 (tr K2 x - tr K1 x) := by
   have h1 : ∀ K ≤ K2, a K2 (tr K x) = a K x := fun K hK => by
    rw [lE]; filter_upwards [(d K2 (tr K x)).coeFn_toLp, (d K x).coeFn_toLp] with z a₁ a₂
    rw [a₁,a₂]; congr 1; dsimp [ker,da]; congr 1
    have v : ∀ k, ((tr K x).1 : ℕ → Q) k = if k < K then (x.1 : ℕ → Q) k else 0 := fun k => by
     simp only [tr,bo,bp,bm,qM]; by_cases hk : k < K
     · rw [x5 hk, sE k (fun m _ hm => by simp [Ne.symm hm])
        (fun hm => absurd (mF.mpr hk) hm)]; simp
     · rw [x6 hk, sZ fun m hm => by have := mF.mp hm; simp [show k ≠ m by omega]]
    simp_rw [v]; rw [← B9 _ hK, add_comm, sZ fun k hk => by
     rw [x6 (E4.mpr (mJ.mp hk).1),u3,u3], zero_add]
    exact sC rfl fun k hk => by simp [mF.mp hk]
   have O : a K2 (tr K2 x - tr K1 x) = a K2 (tr K2 x) - a K2 (tr K1 x) :=
    eq_sub_of_add_eq (by rw [← n,sub_add_cancel])
   rw [O,h1 K2 v9,h1 K1 h]
  have C : tr K2 x - tr K1 x =
   ∑ k ∈ Finset.range K2, ((tr K2 x - tr K1 x).1 : ℕ → Q) k • bl Q p k := by
   have S : tr K2 x - tr K1 x = ∑ k ∈ Finset.Ico K1 K2, (x.1 : ℕ → Q) k • bl Q p k :=
    by dsimp [tr]; rw [← B9 _ h,add_sub_cancel_left]
   have v : ∀ k < K2, ((tr K2 x - tr K1 x).1 : ℕ → Q) k =
    if K1 ≤ k then (x.1 : ℕ → Q) k else 0 := fun k hk => by
    have h1 : ∀ K, ((tr K x).1 : ℕ → Q) k = if k < K then (x.1 : ℕ → Q) k else 0 := fun K => by
     simp only [tr,bo,bp,bm,qM]; by_cases E : k < K
     · rw [x5 E, sE k (fun m _ hm => by simp [Ne.symm hm])
        (fun hm => absurd (mF.mpr E) hm)]; simp
     · rw [x6 E, sZ fun m hm => by have := mF.mp hm; simp [show k ≠ m by omega]]
    rw [show (tr K2 x - tr K1 x).1 = (tr K2 x).1 - (tr K1 x).1 from (v2 _ _).symm, bg
     (Gh _ _) k, Pi.sub_apply, h1 K2, h1 K1, x5 hk]
    by_cases P : K1 ≤ k <;> simp [P,E4.mpr,lt_of_not_ge]
   conv_lhs => rw [S]
   symm; rw [← B9 _ h, sZ fun k hk => by
    rw [v k ((mF.mp hk).trans_le h),x6 (not_le.mpr (mF.mp hk)),zero_smul], zero_add]
   exact sC rfl fun k hk => by rw [v k (mJ.mp hk).2,x5 (mJ.mp hk).1]
  rw [B,i]; have he := (o (Finset.range K2) ((tr K2 x - tr K1 x).1 : ℕ → Q)).2
  rw [← C] at he; exact he
 have b : ∀ x, ∃ y : Lp Q 1 r, Tendsto (fun K => a K x) atTop (𝓝 y) := fun x =>
  cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun e hε => by
   have G : 0 < Cup := A
   obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (l x).cauchySeq (e / Cup) (v4 hε G)
   refine ⟨N,fun K1 h₁ K2 h₂ => ?_⟩
   rcases le_total K1 K2 with F | F
   · rw [y5,y4]
     exact ((f F x).2).trans_lt ((lt_div_iff₀' G).mp
      (by simpa [dist_eq_norm,norm_sub_rev] using hN K1 h₁ K2 h₂))
   · rw [y5]
     exact ((f F x).2).trans_lt ((lt_div_iff₀' G).mp
      (by simpa [dist_eq_norm] using hN K1 h₁ K2 h₂)))
 let Φ : be Q p →L[Q] Lp Q 1 r := LinearMap.mkContinuous
   { toFun := fun x => (b x).choose
     map_add' := fun x y => B1 ((b (x + y)).choose_spec.congr fun K => n K x y)
      ((b x).choose_spec.add (b y).choose_spec)
     map_smul' := fun c x => B1 ((b (c • x)).choose_spec.congr fun K => t K c x)
      ((b x).choose_spec.const_smul c) }
   Cup (fun x => le_of_tendsto_of_tendsto (b x).choose_spec.norm
    ((l x).norm.const_mul Cup) (j8 fun K => by
     have h0 : a 0 x = 0 := by rw [← norm_eq_zero,i]; simp [ker,da]
     have H : tr 0 x = 0 := by simp [tr]
     simpa only [h0,H,v1] using (f (Nat.zero_le K) x).2))
 obtain ⟨iso⟩ := c0 Q r; refine ⟨iso.toContinuousLinearMap.comp Φ,Cdn,by positivity,fun x => ?_⟩
 change Cdn * ‖x‖ ≤ ‖iso (Φ x)‖; rw [iso.norm_map]
 refine le_of_tendsto_of_tendsto ((l x).norm.const_mul Cdn)
  (tendsto_norm.comp (b x).choose_spec) (j8 fun K => ?_)
 have h0 : a 0 x = 0 := by rw [← norm_eq_zero,i]; simp [ker,da]
 have H : tr 0 x = 0 := by simp [tr]
 have hd := (f (Nat.zero_le K) x).1; rw [h0,H,v1,v1] at hd; exact hd

/-- Sub-quadratic isomorphic embedding `ℓ_{p,1}(𝕜) ↪ L₁(0,1; 𝕜)` for `1 < p < 2`. -/
theorem lorentzSeq_isomorphicallyEmbeds_L1 (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp1 : 1 < p)
 (hp2 : p < 2)
 (A : Type*) [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A) :
 IsomorphicallyEmbeds 𝕜 A (Lp 𝕜 1 unitIntervalMeasure) :=
 haveI : Fact (1 ≤ p) := ⟨hp1.le⟩; (IE.oe (aC 𝕜 Measure.count p A hA)).trans
  (dg 𝕜 hp1 hp2)
private lemma ca0 {W : Type*} [MS W] (m : Measure W) [PM m] (hs : ∀ w : W, MT ({w} : Set W)) :
 {w : W | 0 < m {w}}.Countable := by
 have he : {w : W | 0 < m {w}} = ⋃ n : ℕ, {w : W | ((n : R8) + 1)⁻¹ ≤ m {w}} := by
  ext w; simp only [pM,uM]; refine ⟨fun h => ?_, fun ⟨n,hn⟩ => lY
   (ENNReal.inv_pos.mpr (j2.mpr ⟨ENNReal.natCast_ne_top n,q9⟩)) hn⟩
  obtain ⟨n,hn⟩ := q8 (j4 h.ne' (mT m _)); refine ⟨n,?_⟩; rw [← oT (mT m {w})]
  exact (oL (by simpa [v3] using hn.le)).trans' (by rw [oV (C6 n),oA (cA n) z0,oN,o1])
 rw [he]; refine countable_iUnion fun n => Set.Finite.countable (by
  by_contra hi; obtain ⟨F,hF,hC⟩ := Set.Infinite.exists_subset_card_eq hi (n + 2)
  have h1 : ((n + 2 : ℕ) : R8) * ((n : R8) + 1)⁻¹ ≤ 1 :=
   (show _ = ∑ _ ∈ F, ((n : R8) + 1)⁻¹ by simp [hC]).trans_le <| (sL fun w hw => hF hw).trans <|
    (measure_biUnion_finset (fun _ _ _ _ h => disjoint_singleton.mpr h)
     (fun w _ => hs w)).symm.le.trans prob_le_one
  have h2 := mul_le_mul_left h1 ((n : R8) + 1)
  rw [u4,ENNReal.inv_mul_cancel (by positivity) (j2.mpr ⟨ENNReal.natCast_ne_top n,q9⟩),u2,u1] at h2
  norm_cast at h2; omega)
private lemma dh.{u} {W : Type u} [MS W] [StandardBorelSpace W] (K : Type u) [RK K] (m : Measure W)
 [PM m]
 (h6 : ¬ HasPositiveNonatomicPart m) :
 IS K (Lp K 1 m) := by
 have q : ∀ o : W, MT ({o} : Set W) := fun o => by
  have he := H9 W
  have : ({o} : Set W) = embeddingReal W ⁻¹' {embeddingReal W o} :=
   ext fun x => ⟨fun h => by rw [F6.mp h]; rfl, fun h => he.injective (F6.mp h)⟩
  rw [this]; exact he.measurable (j7 _)
 let Atoms : Set W := {o : W | 0 < m {o}}; have z : Atoms.Countable := ca0 m q
 have M : MT Atoms := by
   rcases Atoms.eq_empty_or_nonempty with he | j
   · simp [he]
   · obtain ⟨f,hf⟩ := z.exists_eq_range j
     rw [hf,show range f = ⋃ n,{f n} by ext; simp]
     exact MeasurableSet.iUnion fun n => q (f n)
 have C : Atomsᶜ = {o : W | m {o} = 0} := by ext o; simp [Atoms,pos_iff_ne_zero]
 have D : m Atomsᶜ = 0 := not_not.mp fun j =>
  h6 (show 0 < m {o | m {o} = 0} by rw [← C]; exact pos_iff_ne_zero.mpr j)
 have : Countable Atoms := z.to_subtype; obtain ⟨inj,l⟩ := exists_injective_nat Atoms
 have k : ∀ g : W → R8, (∫⁻ o, g o ∂m) = ∑' a : Atoms, g a.1 * m {a.1} := fun g => by
  have h1 : (∫⁻ o, g o ∂m) = ∫⁻ o in Atoms, g o ∂m := by
   rw [← lintegral_add_compl _ M,setLIntegral_measure_zero _ _ D,u0]
  rw [h1]; have h2 : Atoms = ⋃ a : Atoms, ({a.1} : Set W) := by
   ext o; exact ⟨fun h => uM.mpr ⟨⟨o,h⟩, rfl⟩,
    fun h => by obtain ⟨a,ha⟩ := uM.mp h; rw [F6.mp ha]; exact a.2⟩
  conv_lhs => rw [h2]
  rw [lU (fun a => q a.1) (fun a b h => disjoint_singleton.mpr fun he => h (Subtype.ext he))]
  exact tsum_congr fun a => by rw [lG (q a.1) (g := fun _ => g a.1) fun o hω => x8 g (F6.mp hω),lK]
 have v : ∀ {f1 f2 : W → K}, f1 =ᵐ[m] f2 → ∀ a : Atoms, f1 a.1 = f2 a.1 :=
  fun h a => not_not.mp fun j => a.2.ne' (mA (singleton_subset_iff.mpr j) (ae_iff.mp h))
 classical
 let Jfn : Lp K 1 m → ℕ → K := fun f n => if h : ∃ a : Atoms, inj a = n then
   (((m {h.choose.1}).toReal : ℝ) : K) * (f : W → K) h.choose.1 else 0
 have y : ∀ f, Memℓp (Jfn f) 1 ∧ (∑' n, ‖Jfn f n‖) ≤ ‖f‖ := fun f => by
  have O : (∑' a : Atoms, ‖(f : W → K) a.1‖ₑ * m {a.1}) = eLpNorm f 1 m := by rw [F3,k]
  have Q : Sm fun a : Atoms => (m {a.1}).toReal * ‖(f : W → K) a.1‖ := by
   have j : (∑' a : Atoms, ‖(f : W → K) a.1‖ₑ * m {a.1}) ≠ ⊤ := O.symm ▸ (lP f).2.ne
   have hc : ∀ a : Atoms, ‖(f : W → K) a.1‖ₑ * m {a.1} =
    (((m {a.1}).toNNReal * ‖(f : W → K) a.1‖₊ : NNReal) : R8) := fun a => by
    rw [ENNReal.coe_mul,u5,F4,ENNReal.coe_toNNReal (mT _ _)]
   simp_rw [hc] at j
   exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp j)).congr
    fun a => by rw [NNReal.coe_mul,show ((m {a.1}).toNNReal : ℝ) = (m {a.1}).toReal from rfl,x0]
  have S : Sm fun n => ‖Jfn f n‖ := by
   refine (Function.Injective.summable_iff (f := fun n => ‖Jfn f n‖) l ?_).mp ?_
   · intro n hn
     have j : ¬ ∃ a : Atoms, inj a = n := fun ⟨a,ha⟩ => hn ⟨a,ha⟩; simp only [Jfn,dif_neg j,y2]
   · refine Q.congr fun a => ?_
     have s : ∃ b : Atoms, inj b = inj a := ⟨a,rfl⟩
     dsimp [Function.comp_apply,Jfn]; rw [x7 s,l s.choose_spec,y1,rO,aN tN]
  refine ⟨(memℓp_gen_iff z1).mpr (by simpa using S),v0 ?_⟩
  have H : Function.support (fun n => ‖Jfn f n‖) ⊆ Set.range inj := fun n hn => by
   by_contra X
   have j : ¬ ∃ a : Atoms, inj a = n := fun ⟨a,ha⟩ => X ⟨a,ha⟩
   exact hn (by change ‖Jfn f n‖ = 0; rw [show Jfn f n = 0 from dif_neg j,y2])
  rw [← Function.Injective.tsum_eq l H]
  have Y : ∀ a : Atoms, ‖Jfn f (inj a)‖ = (m {a.1}).toReal * ‖(f : W → K) a.1‖ := fun a => by
   have s : ∃ b : Atoms, inj b = inj a := ⟨a,rfl⟩; dsimp [Jfn]; rw [x7 s, l s.choose_spec, y1, rO,
    aN tN]
  simp_rw [Y]; rw [lD,← O,← tO (tsum_nonneg fun _ => by positivity)]
  congr 1; rw [j1 (fun _ => by positivity) Q]
  exact tsum_congr fun a => by rw [oM tN,oT (mT _ _),ofReal_norm,u5]
 let J : Lp K 1 m →L[K] lp (fun _ : ℕ => K) 1 := LinearMap.mkContinuous
   { toFun := fun f => ⟨Jfn f,(y f).1⟩
     map_add' := fun f1 f2 => lp.ext (funext fun n => by
      change Jfn (f1 + f2) n = Jfn f1 n + Jfn f2 n; dsimp only [Jfn]; split_ifs with h
      · rw [v (lB f1 f2) h.choose,pA,mul_add]
      · rw [u0])
     map_smul' := fun c f => lp.ext (funext fun n => by
      change Jfn (c • f) n = c * Jfn f n; dsimp [Jfn]; split_ifs with h
      · rw [v (lS c f) h.choose,pS,qM]; ring
      · rw [u3]) }
   1 (fun f => by
    dsimp; rw [u1,lW z1]
    simpa using (y f).2)
 let Rfn : lp (fun _ : ℕ => K) 1 → W → K := fun w o =>
  if h : o ∈ Atoms then (((m {o}).toReal)⁻¹ : K) * w (inj ⟨o,h⟩) else 0
 have i : ∀ w, Mb (Rfn w) := fun w U _ => by
  have N : Rfn w ⁻¹' U = (⋃ (a : Atoms) (_ : (((m {a.1}).toReal : ℝ) : K)⁻¹ * w (inj a) ∈ U),
   ({a.1} : Set W)) ∪
   (if (0 : K) ∈ U then Atomsᶜ else ∅) := by
   ext o; by_cases h : o ∈ Atoms
   · simp only [mem_preimage,Rfn,x7 h,mem_union,uM,F6]
     refine ⟨fun hu => Or.inl ⟨⟨o,h⟩, hu, rfl⟩, fun F => F.elim
      (fun ⟨a,hu,he⟩ => by subst he; exact hu)
      (fun hc => by
       by_cases h0 : (0 : K) ∈ U
       · rw [x5 h0] at hc; exact absurd h hc
       · rw [x6 h0] at hc; exact False.elim hc)⟩
   · simp only [mem_preimage,Rfn,dif_neg h,mem_union,uM,F6]
     refine ⟨fun h0 => Or.inr (by rw [x5 h0]; exact h), fun F => F.elim
      (fun ⟨a,_,he⟩ => absurd (he ▸ a.2) h)
      (fun hc => by
       by_cases h0 : (0 : K) ∈ U
       · exact h0
       · rw [x6 h0] at hc; exact False.elim hc)⟩
  rw [N]; exact (MeasurableSet.iUnion fun a : Atoms => MeasurableSet.iUnion fun _ => q a.1).union
   (by by_cases h0 : (0 : K) ∈ U <;> simp [h0,M.compl])
 have t : ∀ w, eLpNorm (Rfn w) 1 m ≤ ofReal ‖w‖ := fun w => by
  have P : Sm fun n => ‖w n‖ := by simpa using (lp.memℓp w).summable z1
  have E : Sm fun a : Atoms => ‖w (inj a)‖ := P.comp_injective l; rw [F3,k]
  have G : ∀ a : Atoms, ‖Rfn w a.1‖ₑ * m {a.1} = ofReal ‖w (inj a)‖ := fun a => by
   have A : 0 < (m {a.1}).toReal := j4 a.2.ne' (mT m _)
   dsimp [Rfn]; rw [x7 a.2, ← ofReal_norm, y1, norm_inv, rO, aP A, ← oT (mT m {a.1}),
    ← oM (by positivity)]
   rw [tO A.le]; have j : (m {a.1}).toReal ≠ 0 := A.ne'; exact x8 ofReal (by
    change (m {a.1}).toReal⁻¹ * ‖w (inj a)‖ * (m {a.1}).toReal = ‖w (inj a)‖; field_simp)
  simp_rw [G]; rw [← j1 (fun _ => nN _) E,lW z1]; refine oL ?_
  simpa using Summable.tsum_le_tsum_of_inj (fun a : Atoms => inj a) l
   (fun _ _ => nN _) (fun _ => v9) E P
 have e : ∀ w, MemLp (Rfn w) 1 m := fun w =>
  ⟨(i w).aestronglyMeasurable,lX (t w) G0⟩
 let R : lp (fun _ : ℕ => K) 1 →L[K] Lp K 1 m := LinearMap.mkContinuous
   { toFun := fun w => (e w).toLp (Rfn w)
     map_add' := fun w1 w2 => by
      rw [lE]; filter_upwards [(e (w1 + w2)).coeFn_toLp, lB ((e w1).toLp _) ((e w2).toLp _),
       (e w1).coeFn_toLp, (e w2).coeFn_toLp] with o a b c d
      rw [a,b,pA,c,d]; dsimp [Rfn]; split_ifs <;> simp [mul_add]
     map_smul' := fun r w => by
      dsimp only [RingHom.id_apply]; rw [lE]
      filter_upwards [(e (r • w)).coeFn_toLp, lS r ((e w).toLp _), (e w).coeFn_toLp] with o a b c
      rw [a,b,pS,c,qM]; dsimp only [Rfn]; by_cases h : o ∈ Atoms
      · rw [x7 h,x7 h]
        simp only [lp.coeFn_smul,pS,qM]; ring
      · rw [dif_neg h,dif_neg h,u3] }
   1 (fun w => by rw [u1,D5,D6,lT]; simpa [ENNReal.toReal_ofReal (norm_nonneg w)] using tM oF (t w))
 refine ⟨fun _ => K, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
  ⟨J,R,fun f => ?_⟩⟩
 rw [lE]; have V : ∀ᵐ o ∂m, o ∈ Atoms := ae_iff.mpr (by
  convert D using 2; ext o; simp [Atoms,pos_iff_ne_zero])
 have B : (R (J f) : W → K) =ᵐ[m] Rfn (J f) := (e (J f)).coeFn_toLp
 filter_upwards [B, V] with o h1 hω
 rw [h1]; dsimp [Rfn,J,LinearMap.mkContinuous_apply,LinearMap.coe_mk,AddHom.coe_mk,Jfn]
 have s : ∃ a : Atoms, inj a = inj ⟨o,hω⟩ := ⟨⟨o,hω⟩, rfl⟩
 have T : s.choose = ⟨o,hω⟩ := l s.choose_spec
 have hp : (m {o}).toReal ≠ 0 := (j4 hω.ne' (mT _ _)).ne'; rw [x7 hω, x7 s, T, ← u4,
  H7 (by exact_mod_cast hp), u1]
private lemma di {W : Type*} [MS W] [StandardBorelSpace W] (K : Type*) [RK K] (m : Measure W) [PM m]
 (h6 : HasPositiveNonatomicPart m) :
 IE K (Lp K 1 uI) (Lp K 1 m) := by
 have J : ∀ w : W, MT ({w} : Set W) := fun _ => j7 _; let S : Set W := {w : W | m {w} = 0}
 have s : 0 < m S := h6; have k1 : Sᶜ.Countable := (ca0 m J).mono fun _ h => pos_iff_ne_zero.mpr h
 have Y : MT S := by
  rw [← compl_compl S]; refine MeasurableSet.compl ?_; rcases Sᶜ.eq_empty_or_nonempty with he | hD
  · simp [he]
  · obtain ⟨f,hf⟩ := k1.exists_eq_range hD
    rw [hf,show range f = ⋃ n,{f n} by ext; simp]
    exact MeasurableSet.iUnion fun n => J (f n)
 have k2 : NullSingletonClass (m.restrict S) := ⟨fun w => by
  rw [rS (J w)]; by_cases h : w ∈ S
  · rwa [A8 (singleton_subset_iff.mpr h)]
  · rw [show {w} ∩ S = ∅ from H3.mpr fun _ ⟨hx,hs⟩ => h (F6.mp hx ▸ hs),
     mX]⟩
 have l : m S ≠ ⊤ := mT m S; let μ0 : Measure W := (m S)⁻¹ • m.restrict S; have : PM μ0 := ⟨by
  simp [μ0,ENNReal.inv_mul_cancel s.ne' l]⟩
 set emb : W → R := embeddingReal W
 have o : MeasurableEmbedding emb := H9 W
 set v : Measure R := Measure.map emb μ0; have : PM v := (q7 o.measurable.aemeasurable).mpr ‹_›
 have ho : NullSingletonClass v := ⟨fun x => by
  rw [Measure.map_apply o.measurable (j7 x)]; by_cases hr : ∃ w, emb w = x
  · obtain ⟨w,rfl⟩ := hr
    rw [show emb ⁻¹' {emb w} = {w} by
     ext z; exact ⟨fun h => o.injective h,fun h => by rw [F6.mp h]; rfl⟩]
    simp [μ0,measure_singleton (μ := m.restrict S) w]
  · rw [show emb ⁻¹' {x} = ∅ from H3.mpr fun z h => hr ⟨z,h⟩,mX]⟩
 let G : R → R := fun x => (v (Iic x)).toReal; have i : Monotone G := fun _ _ h => tM (mT _ _)
  (mM (Iic_subset_Iic.mpr h))
 have B : ∀ x, G x ∈ Icc (0 : R) 1 := fun x => ⟨tN, by simpa using tM q9 (prob_le_one (μ := v))⟩
 have O : Measure.map G v = uI := by
  have : PM uI := ⟨by simp [unitIntervalMeasure,Real.volume_Ioo]⟩
  have : PM (Measure.map G v) := (q7 i.measurable.aemeasurable).mpr ‹_›
  refine Measure.ext_of_Iic _ _ fun u => ?_
  rw [Measure.map_apply i.measurable mQ]; by_cases U : u < 0
  · have t : G ⁻¹' Iic u = ∅ := ext fun x =>
     ⟨fun h => absurd ((B x).1.trans h) (not_le.mpr U),False.elim⟩
    have N : uI (Iic u) = 0 := by
     rw [uI, unitIntervalMeasure, rS mQ,
      show Iic u ∩ Ioo 0 1 = ∅ from H3.mpr fun _ ⟨h1,h2⟩ =>
       not_lt_of_ge (h1.trans U.le) h2.1, mX]
    rw [t,mX,N]
  by_cases X : 1 ≤ u
  · have V : G ⁻¹' Iic u = univ := ext fun x => ⟨fun _ => trivial,fun _ => (B x).2.trans X⟩
    have N : uI (Iic u) = 1 := by
     rw [uI,unitIntervalMeasure,rS mQ,
      inter_eq_self_of_subset_right fun x hx => hx.2.le.trans X,vO]; simp
    rw [V,measure_univ,N]
  have hu : u ∈ Ico (0 : R) 1 := ⟨E4.mp U,not_le.mp X⟩; have N : uI (Iic u) = ENNReal.ofReal u := by
   rw [uI, unitIntervalMeasure, rS mQ,
    show Iic u ∩ Ioo 0 1 = Ioc 0 u by
     ext x; simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_Ioc]
     exact ⟨fun ⟨h1,h2,_⟩ => ⟨h2,h1⟩, fun ⟨h1,h2⟩ => ⟨h2,h1,h2.trans_lt hu.2⟩⟩,
    vC, v1]
  rw [N]; set A := G ⁻¹' Iic u; by_cases Q : A.Nonempty
  · have P : BddAbove A := by
     have h8 : (⨆ n : ℕ, v (Iic (n : R))) = 1 := by
      rw [← (Monotone.measure_iUnion fun _ _ h => Iic_subset_Iic.mpr (by exact_mod_cast h)),
       show (⋃ n : ℕ, Iic (n : R)) = univ by
        ext x; simp only [uM,mem_Iic,mem_univ,iff_true]
        exact exists_nat_ge x, measure_univ]
     obtain ⟨n,hn⟩ := lt_iSup_iff.mp (show ofReal u < ⨆ n : ℕ, v (Iic (n : R)) by
      rw [h8,← o1]; exact (oJ z1).mpr
       hu.2)
     refine ⟨n,fun x hx => E4.mp fun hI => not_le.mpr hn ?_⟩
     rw [← oT (mT v _)]; exact oL ((i hI.le).trans hx)
    set a := sSup A; have M : A ⊆ Iic a := fun x hx => le_csSup P hx
    have q : Iio a ⊆ A := fun x hx => by
     obtain ⟨y,k0,hO⟩ := exists_lt_of_lt_csSup Q hx; exact (i hO.le).trans k0
    have C : v (Iio a) = v (Iic a) := by
     refine v8 (mM Iio_subset_Iic_self) ?_
     rw [← Iio_union_right]
     exact (measure_union_le (Iio a) {a}).trans (by rw [measure_singleton (μ := v),u0])
    have hW : v A ≤ ENNReal.ofReal u := by
     refine (mM M).trans ?_
     rw [← C]; have V : Iio a = ⋃ n : ℕ, Iic (a - ((n : R) + 1)⁻¹) := by
      ext x; simp only [mem_Iio,uM,mem_Iic]
      refine ⟨fun h => ?_, fun ⟨_,hn⟩ => hn.trans_lt (sub_lt_self a (by positivity))⟩
      obtain ⟨n,hn⟩ := q8 (sub_pos.mpr h)
      exact ⟨n,by linarith [show ((n : R) + 1)⁻¹ < a - x by simpa [one_div] using hn]⟩
     rw [V, (Monotone.measure_iUnion fun _ _ h => Iic_subset_Iic.mpr
      (sub_le_sub_left (inv_anti₀ (by positivity)
       (by exact_mod_cast C7 h 1)) a))]
     refine iSup_le fun n => ?_
     have j : a - ((n : R) + 1)⁻¹ ∈ A := q (sub_lt_self a (by positivity))
     rw [← oT (mT v _)]; exact oL j
    have hY : ofReal u ≤ v A := by
     refine le_trans ?_ (mM q)
     rw [C]; have hh : Iic a = ⋂ n : ℕ, Iic (a + ((n : R) + 1)⁻¹) := by
      ext x; simp only [mem_Iic,mem_iInter]
      refine ⟨fun h _ => h.trans (A6 (by positivity)), fun h => D8 fun ε hε => ?_⟩
      obtain ⟨n,hn⟩ := q8 hε; exact (h n).trans (u8 (by simpa [one_div] using hn.le) a)
     rw [hh, (Antitone.measure_iInter (fun _ _ h => Iic_subset_Iic.mpr (u8
      (inv_anti₀ (C6 _) (by gcongr)) a))
      (fun _ => mQ.nullMeasurableSet) ⟨0,mT _ _⟩)]
     refine le_iInf fun n => ?_
     have Z : a + ((n : R) + 1)⁻¹ ∉ A := fun hm => E4.mpr (le_csSup P hm) (A7 a (by positivity))
     rw [← oT (mT v _)]; exact oL (not_le.mp Z).le
    exact v8 hW hY
  · rw [not_nonempty_iff_eq_empty.mp Q,mX]
    rcases C5 hu.1 with rfl | hG
    · simp
    · exfalso
      have h7 : (⨅ n : ℕ, v (Iic (-(n : R)))) = 0 := by
       rw [← (Antitone.measure_iInter (fun _ _ h => Iic_subset_Iic.mpr
        (neg_le_neg (by exact_mod_cast h))) (fun _ => mQ.nullMeasurableSet)
        ⟨0,mT _ _⟩), show (⋂ n : ℕ, Iic (-(n : R))) = ∅ by
         ext x; simp only [mem_iInter,mem_Iic,mem_empty_iff_false,iff_false,not_forall,not_le]
         obtain ⟨n,hn⟩ := exists_nat_gt (-x); exact ⟨n,neg_lt.mp hn⟩, mX]
      obtain ⟨n,hn⟩ := iInf_lt_iff.mp (h7.symm ▸ oP.mpr hG : (⨅ n : ℕ, v (Iic (-(n : R)))) < ofReal
       u)
      exact Q ⟨-(n : R), (j3 hu.1).mp ((oT (mT _ _)).trans_le hn.le)⟩
 have H : Mb (G ∘ emb) := i.measurable.comp o.measurable
 have D : Measure.map (G ∘ emb) (m.restrict S) = m S • uI := by
  have h1 : Measure.map (G ∘ emb) μ0 = uI := by
   rw [← Measure.map_map i.measurable o.measurable]; exact O
  have h2 : m.restrict S = m S • μ0 := by simp [μ0,smul_smul,ENNReal.mul_inv_cancel s.ne' l]
  rw [h2,Measure.map_smul,h1]
 have k : ∀ (g : R → K), Mb g → eLpNorm (S.indicator (g ∘ G ∘ emb)) 1 m = m S * eLpNorm g 1 uI :=
  fun g p => by
   rw [F3, F3,
    show (fun w => ‖S.indicator (g ∘ G ∘ emb) w‖ₑ) = S.indicator (fun w => ‖g (G (emb w))‖ₑ)
     by ext w; by_cases h : w ∈ S <;> simp [h],
    lI Y]
   have h9 := lintegral_map (μ := m.restrict S) p.enorm H; dsimp [Function.comp_apply] at h9
   rw [← h9,D,lintegral_smul_measure,qM]
 have E : ∀ {g1 g2 : R → K}, g1 =ᵐ[uI] g2 →
  S.indicator (g1 ∘ G ∘ emb) =ᵐ[m] S.indicator (g2 ∘ G ∘ emb) := by
  intro g1 g2 h; have hs : ∀ᵐ w ∂m.restrict S, g1 ((G ∘ emb) w) = g2 ((G ∘ emb) w) :=
   ae_of_ae_map H.aemeasurable (by rw [D]; exact Measure.ae_smul_measure h _)
  rw [ae_restrict_iff' Y] at hs; exact hs.mono fun w hω => by
   by_cases hm : w ∈ S
   · rw [iM hm,iM hm]; exact hω hm
   · rw [F7 hm,F7 hm]
 let mkFn : Lp K 1 uI → W → K := fun h => S.indicator (((lA h).mk h) ∘ G ∘ emb)
 have j : ∀ h, MemLp (mkFn h) 1 m := fun h => by
  have p := (lA h).stronglyMeasurable_mk.measurable
  refine ⟨((p.comp H).indicator Y).aestronglyMeasurable,?_⟩
  rw [k _ p,eLpNorm_congr_ae (lA h).ae_eq_mk.symm]; exact eL l.lt_top (lP h).2
 let T : Lp K 1 uI →L[K] Lp K 1 m := LinearMap.mkContinuous
   { toFun := fun h => (j h).toLp (mkFn h)
     map_add' := fun h₁ h₂ => by
      rw [lE]; have F := E ((lA (h₁ + h₂)).ae_eq_mk.symm.trans <| (lB h₁ h₂).trans
       ((lA h₁).ae_eq_mk.add (lA h₂).ae_eq_mk))
      filter_upwards [(j (h₁ + h₂)).coeFn_toLp, F, lB ((j h₁).toLp _) ((j h₂).toLp _),
       (j h₁).coeFn_toLp, (j h₂).coeFn_toLp] with w a b c d e
      rw [a]; dsimp only [mkFn]; rw [b,c,pA,d,e]; by_cases hm : w ∈ S <;> simp [mkFn,hm]
     map_smul' := fun r h => by
      dsimp [RingHom.id_apply]; rw [lE]; have F := E ((lA (r • h)).ae_eq_mk.symm.trans <|
       (lS r h).trans ((lA h).ae_eq_mk.const_smul r))
      filter_upwards [(j (r • h)).coeFn_toLp, F, lS r ((j h).toLp _),
       (j h).coeFn_toLp] with w a b c d
      rw [a]; dsimp [mkFn]; rw [b,c,pS,d]; by_cases hm : w ∈ S <;> simp [mkFn,hm] }
   (m S).toReal (fun h => v0 <| by
    have p := (lA h).stronglyMeasurable_mk.measurable; rw [D5, D6, lT, k _ p, eLpNorm_congr_ae
     (lA h).ae_eq_mk.symm, tU,
     lD])
 refine ⟨T,(m S).toReal,j4 s.ne' l,fun h => v0 ?_⟩
 have p := (lA h).stronglyMeasurable_mk.measurable; change _ = ‖(j h).toLp (mkFn h)‖
 rw [lT,k _ p,eLpNorm_congr_ae (lA h).ae_eq_mk.symm,tU,lD]
private lemma dk {Ω' : Type*} [MS Ω'] {K : Type*} [RK K] (v : Measure Ω') {E₁ : Type*} {E₂ : Type*}
 [NG E₁] [NS K E₁] [CS E₁]
 [NG E₂] [NS K E₂] [CS E₂]
 (h : IE K E₁ E₂) :
 IE K (PT K E₁ (Lp K 1 v)) (PT K E₂ (Lp K 1 v)) := by
 obtain ⟨T,c,hc,hT⟩ := h; let e₁ := bb K v E₁
 let e₂ := bb K v E₂; have g : ∀ f : Lp E₁ 1 v, MemLp (fun w => T ((f : Ω' → E₁) w)) 1 v := fun f =>
  mY.mpr (T.integrable_comp (mY.mp (lP f)))
 let mapT : Lp E₁ 1 v →L[K] Lp E₂ 1 v := LinearMap.mkContinuous
   { toFun := fun f => (g f).toLp _
     map_add' := fun f1 f2 => by
      rw [lE]; filter_upwards [(g (f1 + f2)).coeFn_toLp, lB f1 f2, lB ((g f1).toLp _)
       ((g f2).toLp _),
       (g f1).coeFn_toLp, (g f2).coeFn_toLp] with w a b c' d e
      rw [a,b,pA,map_add,c',pA,d,e]
     map_smul' := fun r f => by
      dsimp [RingHom.id_apply]; rw [lE]; filter_upwards [(g (r • f)).coeFn_toLp, lS r f,
       lS r ((g f).toLp _), (g f).coeFn_toLp] with w a b c' d
      rw [a,b,pS,map_smul,c',pS,d] }
   ‖T‖ (fun f => by
    dsimp [LinearMap.coe_mk,AddHom.coe_mk]; rw [lT,lD,F3,F3,← tO (nN T),← tU]
    refine tM (eM oF (by simpa [eLpNorm_one_eq_lintegral_enorm] using (lP f).2.ne)) ?_
    rw [← lintegral_const_mul'' _ (lA f).enorm]; exact lM fun w => by
     simp only [← ofReal_norm,← oM (nN T)]; exact oL (T.le_opNorm _))
 have i : IE K (Lp E₁ 1 v) (Lp E₂ 1 v) := ⟨mapT, c, hc, fun f => by
  change c * ‖f‖ ≤ ‖(g f).toLp _‖; rw [lT,lD,F3,F3,← tO hc.le,← tU]; refine tM (by
   simpa [eLpNorm_one_eq_lintegral_enorm] using (g f).2.ne) ?_
  rw [← lintegral_const_mul'' _ (lA f).enorm]; exact lM fun w => by
   simp only [← ofReal_norm,← oM hc.le]; exact oL (hT _)⟩
 exact (IE.oe e₁.toContinuousLinearEquiv).trans <| i.trans (IE.oe e₂.symm.toContinuousLinearEquiv)
private lemma dl {K : Type*} [RK K] (E : Type*) (F : Type*) [NG E] [NS K E] [CS E] [NG F] [NS K F]
 [CS F] :
 IE K (PT K E F) (PT K F E) := by
 let sw1 : PT K E F →L[K] PT K F E := PT.lf <| LinearMap.mkContinuous₂
   (LinearMap.mk₂ K (fun x y => PT.tm y x)
    (fun _ _ _ => by simp [map_add]) (fun _ _ _ => by simp [map_smul])
    (fun _ _ _ => by simp [map_add]) (fun _ _ _ => by simp [map_smul]))
   1 (fun x y => by dsimp; rw [PT.nt,u1,u5])
 let sw2 : PT K F E →L[K] PT K E F := PT.lf <| LinearMap.mkContinuous₂
   (LinearMap.mk₂ K (fun x y => PT.tm y x)
    (fun _ _ _ => by simp [map_add]) (fun _ _ _ => by simp [map_smul])
    (fun _ _ _ => by simp [map_add]) (fun _ _ _ => by simp [map_smul]))
   1 (fun x y => by dsimp; rw [PT.nt,u1,u5])
 refine IsComplementedSubspace.isomorphicallyEmbeds ⟨sw1,sw2,fun u => ?_⟩
 have h : sw2.comp sw1 = ContinuousLinearMap.id K _ := PT.et fun x y => by simp [sw1,sw2,PT.lt]
 exact congrFun (x8 DFunLike.coe h) u
private lemma dm (K : Type*) [RK K] : IE K (PT K (Lp K 1 uI) (Lp K 1 uI))
  (Lp K 1 (unitIntervalMeasure.prod uI)) := by
 have : PM uI := ⟨by simp [unitIntervalMeasure,Real.volume_Ioo]⟩
 let ν2 := unitIntervalMeasure.prod uI; have i : ∀ f g : Lp K 1 uI,
  MemLp (fun q : R × R => (f : R → K) q.1 * (g : R → K) q.2) 1 ν2 := fun f g => by
  have hasm : AM (fun q : R × R => (f : R → K) q.1 * (g : R → K) q.2) ν2 :=
   ((lA f).comp_quasiMeasurePreserving qF).mul ((lA g).comp_quasiMeasurePreserving qS)
  refine ⟨hasm,?_⟩
  rw [F3,lintegral_prod _ hasm.enorm]; simp_rw [enorm_mul,lintegral_const_mul'' _ (lA g).enorm]
  rw [lintegral_mul_const'' _ (lA f).enorm]; exact eL
   (by simpa [eLpNorm_one_eq_lintegral_enorm] using (lP f).2)
   (by simpa [eLpNorm_one_eq_lintegral_enorm] using (lP g).2)
 let M2 : PT K (Lp K 1 uI) (Lp K 1 uI) →L[K] Lp K 1 ν2 := PT.lf <| LinearMap.mkContinuous₂
  (LinearMap.mk₂ K (fun f g => (i f g).toLp _) (fun f1 f2 g => by
    rw [lE]; filter_upwards [(i (f1 + f2) g).coeFn_toLp, qF.ae (lB f1 f2), lB ((i f1 g).toLp _)
     ((i f2 g).toLp _),
     (i f1 g).coeFn_toLp, (i f2 g).coeFn_toLp] with q a b c d e
    rw [a,b,pA,add_mul,c,pA,d,e])
   (fun r f g => by
    rw [lE]; filter_upwards [(i (r • f) g).coeFn_toLp, qF.ae (lS r f), lS r ((i f g).toLp _),
     (i f g).coeFn_toLp] with q a b c d
    rw [a,b,pS,qM,u4,c,pS,d,qM])
   (fun f g1 g2 => by
    rw [lE]; filter_upwards [(i f (g1 + g2)).coeFn_toLp, qS.ae (lB g1 g2), lB ((i f g1).toLp _)
     ((i f g2).toLp _),
     (i f g1).coeFn_toLp, (i f g2).coeFn_toLp] with q a b c d e
    rw [a,b,pA,mul_add,c,pA,d,e])
   (fun r f g => by
    rw [lE]; filter_upwards [(i f (r • g)).coeFn_toLp, qS.ae (lS r g), lS r ((i f g).toLp _),
     (i f g).coeFn_toLp] with q a b c d
    rw [a,b,pS,qM,u6,c,pS,d,qM]))
  1 (fun f g => v0 <| by
   dsimp [LinearMap.mk₂_apply]; rw [u1,lT,lD,lD,F3,F3,F3,lintegral_prod _ (i f g).1.enorm]
   simp_rw [enorm_mul,lintegral_const_mul'' _ (lA g).enorm]
   rw [lintegral_mul_const'' _ (lA f).enorm,tU])
 let eB := bb K uI (Lp K 1 uI); have y : ∀ (v : Lp K 1 uI) (g : Lp K 1 uI),
  (eB (PT.tm v g) : R → Lp K 1 uI) =ᵐ[uI] fun t => (g : R → K) t • v :=
  fun v g => bc K uI (Lp K 1 uI) v g
 have n : ∀ (S : Finset (Lp K 1 uI)) (F : Lp K 1 uI → Lp (Lp K 1 uI) 1 uI),
  ((∑ a ∈ S, F a : Lp _ 1 _) : R → _) =ᵐ[uI] fun x => ∑ a ∈ S, (F a : R → _) x := fun S F => by
  classical
  induction S using Finset.induction_on with
  | empty =>
   filter_upwards [lZ (Lp K 1 uI) 1 uI] with _ h
   rw [sY,sY,h]; rfl
  | @insert a S ha ih =>
   rw [sI ha]; filter_upwards [lB (F a) (∑ b ∈ S, F b), ih] with _ h1 h2; rw [h1,pA,h2,sI ha]
 have o : ∀ (S : Finset (Lp K 1 uI)) (F : Lp K 1 uI → Lp K 1 ν2),
  ((∑ a ∈ S, F a : Lp K 1 ν2) : R × R → K) =ᵐ[ν2] fun x => ∑ a ∈ S, (F a : R × R → K) x := by
  intro S F; classical
  induction S using Finset.induction_on with
  | empty =>
   filter_upwards [lZ K 1 ν2] with _ h
   rw [sY,sY,h]; rfl
  | @insert a S ha ih =>
   rw [sI ha]; filter_upwards [lB (F a) (∑ b ∈ S, F b), ih] with _ h1 h2; rw [h1,pA,h2,sI ha]
 have A : ∀ (sf : SF R (Lp K 1 uI)) (j : Ig sf uI),
  ‖M2 (eB.symm ((mY.mpr j).toLp sf))‖ = ‖(mY.mpr j).toLp sf‖ := by
  intro sf j; classical
  let ic : Lp K 1 uI → Lp K 1 uI := fun v => indicatorConstLp 1 (sf.measurableSet_fiber v) (mT _ _)
   (1 : K)
  have m : ∀ v, (ic v : R → K) =ᵐ[uI] (sf ⁻¹' {v}).indicator (fun _ => (1 : K)) := fun _ => iF
  have H : (mY.mpr j).toLp sf = ∑ v ∈ sf.range, eB (PT.tm v (ic v)) := by
   rw [lE]; have D : ∀ v ∈ sf.range, ∀ᵐ t ∂uI,
    (eB (PT.tm v (ic v)) : R → Lp K 1 uI) t = (sf ⁻¹' {v}).indicator (fun _ => v) t := fun v _ => by
    filter_upwards [y v (ic v), m v] with t a b
    rw [a,b]; by_cases ht : t ∈ sf ⁻¹' {v} <;> simp [ht]
   filter_upwards [(mY.mpr j).coeFn_toLp, n sf.range (fun v => eB (PT.tm v (ic v))),
    sf.range.eventually_all.mpr D] with t a b c
   rw [a, b, sC rfl fun v hv => c v hv, sE (sf t)
     (fun v _ h => F7 (s := sf ⁻¹' {v}) (fun hm => h (F6.mp hm).symm) _)
     (fun h => absurd (sf.mem_range_self t) h),
    iM (s := sf ⁻¹' {sf t}) (mem_singleton (sf t)) _]
  have B : (M2 (eB.symm ((mY.mpr j).toLp sf)) : R × R → K) =ᵐ[ν2] fun q => ∑ v ∈ sf.range,
    (v : R → K) q.1 * (sf ⁻¹' {v}).indicator (fun _ => (1 : K)) q.2 := by
   rw [H,E1,E1]; simp_rw [LinearIsometryEquiv.symm_apply_apply]
   have D : ∀ v ∈ sf.range, ∀ᵐ q ∂ν2, (M2 (PT.tm v (ic v)) : R × R → K) q =
     (v : R → K) q.1 * (sf ⁻¹' {v}).indicator (fun _ => (1 : K)) q.2 := fun v _ => by
    have J : M2 (PT.tm v (ic v)) = (i v (ic v)).toLp _ := PT.lt _ v (ic v)
    rw [J]; filter_upwards [(i v (ic v)).coeFn_toLp, qS.ae (m v)] with q h1 h2; rw [h1,h2]
   filter_upwards [o sf.range (fun v => M2 (PT.tm v (ic v))),
    sf.range.eventually_all.mpr D] with q h1 h2
   rw [h1,sC rfl fun v hv => h2 v hv]
  have z : AM (fun q : R × R => ∑ v ∈ sf.range,
   (v : R → K) q.1 * (sf ⁻¹' {v}).indicator (fun _ => (1 : K)) q.2) ν2 :=
   B5 sf.range fun v _ => ((lA v).comp_quasiMeasurePreserving qF).mul
     ((G8.indicator (sf.measurableSet_fiber v)).comp_quasiMeasurePreserving
       qS)
  rw [lD, lT, F3, F3, lH (B.mono fun q h => by rw [h]), lintegral_prod_symm _ z.enorm]
  congr 1; refine lC fun t => ?_; have M : ∀ s, (∑ v ∈ sf.range,
   (v : R → K) s * (sf ⁻¹' {v}).indicator (fun _ => (1 : K)) t) = (sf t : R → K) s :=
   fun s => by
    rw [sE (sf t) (fun v _ h => by
      rw [F7 (s := sf ⁻¹' {v}) (fun hm => h (F6.mp hm).symm),u3])
     (fun h => absurd (sf.mem_range_self t) h),
     iM (s := sf ⁻¹' {sf t}) (mem_singleton (sf t)), u2]
  simp_rw [M]; rw [← F3,← ofReal_norm,lD,oT (Lp.eLpNorm_ne_top (sf t))]
 refine ⟨M2,1,z1,fun u => ?_⟩
 have l : ‖M2‖ ≤ 1 := (PT.nl _).trans (H2 _ z0 _)
 have G : ∀ w : Lp (Lp K 1 uI) 1 uI, ‖M2 (eB.symm w)‖ = ‖w‖ := fun w => by
  refine v8 ((M2.le_opNorm _).trans ((gR l (nN _)).trans_eq (by rw [u1,lV]))) ?_
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hd := Lp.simpleFunc.dense (E := Lp K 1 uI) (p := 1) (μ := uI) q9
  obtain ⟨g,O,N⟩ := Metric.mem_closure_iff.mp (hd w) (ε / 2) (v6 hε)
  let gs : Lp.simpleFunc (Lp K 1 uI) 1 uI := ⟨g,O⟩; let sf := Lp.simpleFunc.toSimpleFunc gs
  have k : (sf : R → Lp K 1 uI) =ᵐ[uI] g := D9 gs; have j : Ig sf uI := (mY.mp (lP g)).congr k.symm
  have C : (mY.mpr j).toLp sf = g := by rw [lE]; exact (MemLp.coeFn_toLp _).trans k
  have h1 := A sf j; rw [C] at h1; have h2 : ‖w - g‖ < ε / 2 := by simpa [dist_eq_norm] using N
  have h3 : ‖M2 (eB.symm g) - M2 (eB.symm w)‖ ≤ ‖w - g‖ := by
   rw [← map_sub,← map_sub,y4]; exact (M2.le_opNorm _).trans ((gR l
    (nN _)).trans_eq (by rw [u1,lV]))
  have h4 := norm_sub_norm_le w g; have h5 := norm_sub_norm_le (M2 (eB.symm g)) (M2 (eB.symm w))
  linarith
 rw [u1,← eB.norm_map u,← G (eB u),LinearIsometryEquiv.symm_apply_apply]

/-- Sub-quadratic scalar `L₁(Ω, μ)` atomic/nonatomic dichotomy for `1 < p < 2`. -/
theorem scalar_L1_dichotomy_subquadratic.{u} {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω]
 (𝕜 : Type u) [RCLike 𝕜] (μ : Measure Ω) [IsProbabilityMeasure μ]
 {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
 (A B P Q : Type u)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
 [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
 [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [CompleteSpace Q]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A)
 (hB : IsLorentzSpace 𝕜 (volume.restrict (Ioo (0 : ℝ) 1)) p 1 B)
 (hP : IsProjectiveTensor 𝕜 A (Lp 𝕜 1 μ) P)
 (hQ : IsProjectiveTensor 𝕜 B (Lp 𝕜 1 μ) Q) :
 IsomorphicallyEmbeds 𝕜 P Q ↔ HasPositiveNonatomicPart μ := by
 have : Fact (1 ≤ p) := ⟨hp1.le⟩; refine ⟨fun e => by_contra fun a => ?_,fun a => ?_⟩
 · have : Nontrivial (Lp 𝕜 1 μ) := ⟨⟨0, indicatorConstLp 1 MeasurableSet.univ (mT _ _)
    (1 : 𝕜), fun h => by
     have := x8 norm h.symm; rw [y2,norm_indicatorConstLp one_ne_zero q9] at this; simp at this⟩⟩
   exact stabilizationClass_nonembedding 𝕜 hp1 A B (Lp 𝕜 1 μ) (Lp 𝕜 1 μ) P Q hA hB
    (dh 𝕜 μ a) hP hQ e
 · have c := dm 𝕜; have eA := aC 𝕜 Measure.count p A hA
   have eB := aC 𝕜 uI p B hB; have eP := aY hP PT.ip; have eQ := aY PT.ip hQ
   obtain ⟨isoμ⟩ := c0 𝕜 μ
   obtain ⟨iso2⟩ := c0 𝕜
    (unitIntervalMeasure.prod uI)
   have d : IE 𝕜 A (Lp 𝕜 1 uI) := (IE.oe eA).trans (dg 𝕜 hp1 hp2)
   have i : IE 𝕜 (Lp 𝕜 1 μ) (Lp 𝕜 1 uI) := ⟨isoμ.toContinuousLinearMap,1,z1,fun f => by simp⟩
   have j : IE 𝕜 (Lp 𝕜 1 (unitIntervalMeasure.prod uI)) (Lp 𝕜 1 uI) :=
    ⟨iso2.toContinuousLinearMap,1,z1,fun f => by simp⟩
   have : Nontrivial B := by
    have h1 : (bl 𝕜 p 0) ≠ 0 := fun h => by have := bn 𝕜 p 0; rw [h,y2] at this; linarith
    obtain ⟨g₀,b⟩ : ∃ g : bf 𝕜 p, g ≠ 0 := by
     refine ⟨⟨AEEqFun.mk (fun _ => (1 : 𝕜)) G8,?_⟩, fun h => ?_⟩
     · rw [ak p 1 (aK _ _),
        show (fun _ : R => (1 : 𝕜)) = univ.indicator (fun _ => (1 : 𝕜)) by ext; simp,
        as uI (z1.trans hp1)]
       simp [unitIntervalMeasure,Real.volume_Ioo]
     · have := x8 norm h
       rw [y2] at this; change (eN uI p 1
        (AEEqFun.mk (fun _ => (1 : 𝕜)) G8)).toReal = 0 at this
       rw [ak p 1 (aK _ _)] at this
       rw [show (fun _ : R => (1 : 𝕜)) = univ.indicator fun _ => (1 : 𝕜) by ext; simp,
        as uI (z1.trans hp1),
        show uI univ = 1 by simp [unitIntervalMeasure,Real.volume_Ioo]]
        at this
       simp only [ENNReal.one_rpow,u2,nnnorm_one,ENNReal.coe_one,tO (z1.trans hp1).le] at this
       linarith
    exact ⟨⟨0,eB.symm g₀,fun h => b (by simpa using x8 eB h.symm)⟩⟩
   exact (IE.oe eP.toContinuousLinearEquiv).trans <| (dk μ d).trans <| (dl _ _).trans <|
     (dk uI i).trans <| c.trans <| j.trans <| (di 𝕜 μ a).trans <|
       (aZ 𝕜 (Lp 𝕜 1 μ) B).isomorphicallyEmbeds.trans <| (dl _ _).trans
         (IE.oe eQ.toContinuousLinearEquiv)
end SharpnessAndDichotomy
end Arxiv261127153

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27153.main := by
  intro 𝕜 _ p hp A B X Y P Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hB hX _ hP hQ
  exact Arxiv261127153.arxiv_2611_27153 𝕜 p hp A B X Y P Q hA hB hX hP hQ
