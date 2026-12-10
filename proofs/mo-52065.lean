import OMAStatements.S_mo_52065

namespace MO52065Proof

open MeasureTheory Filter Topology ComplexInnerProductSpace
open scoped ENNReal ContDiff FourierTransform

private noncomputable abbrev H := OMA.S_mo_52065.H
private noncomputable abbrev F : H ≃ₗᵢ[ℂ] H := Lp.fourierTransformₗᵢ ℝ ℂ

/-! ### Part 0: General L² and Hilbert-space helper lemmas -/

private lemma l2_norm_sq_eq_integral (u : H) :
    ‖u‖ ^ 2 = ∫ x : ℝ, ‖u x‖ ^ 2 ∂volume := by
  apply Complex.ofReal_injective
  have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) = inner ℂ u u := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [h1, L2.inner_def]
  have h2 : (fun x : ℝ => inner ℂ (u x) (u x)) = fun x : ℝ => ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
    ext x
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [h2]
  exact integral_ofReal

private lemma integrable_norm_sq_l2 (u : H) :
    Integrable (fun x : ℝ => ‖u x‖ ^ 2) volume := by
  have h := (Lp.memLp u).integrable_norm_rpow (by norm_num) (by norm_num)
  simpa [Real.rpow_two] using h

private lemma integral_mul_norm_le_l2 (u v : H) :
    Integrable (fun x : ℝ => ‖u x‖ * ‖v x‖) volume ∧
      ∫ x : ℝ, ‖u x‖ * ‖v x‖ ∂volume ≤ ‖u‖ * ‖v‖ := by
  have hu2 : Integrable (fun x : ℝ => ‖u x‖ ^ 2) volume := integrable_norm_sq_l2 u
  have hv2 : Integrable (fun x : ℝ => ‖v x‖ ^ 2) volume := integrable_norm_sq_l2 v
  have hint : Integrable (fun x : ℝ => ‖u x‖ * ‖v x‖) volume := by
    refine Integrable.mono' (hu2.add hv2) ?_ ?_
    · exact (Lp.aestronglyMeasurable u).norm.mul (Lp.aestronglyMeasurable v).norm
    · filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖u x‖ - ‖v x‖)]
  refine ⟨hint, ?_⟩
  by_cases hu0 : ‖u‖ = 0
  · have hu_zero : u = 0 := norm_eq_zero.mp hu0
    subst hu_zero
    have hae : (fun x : ℝ => ‖(0 : H) x‖ * ‖v x‖) =ᵐ[volume] fun _ => (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 volume] with x hx
      rw [hx]; simp
    rw [integral_congr_ae hae, integral_zero, norm_zero, zero_mul]
  · by_cases hv0 : ‖v‖ = 0
    · have hv_zero : v = 0 := norm_eq_zero.mp hv0
      subst hv_zero
      have hae : (fun x : ℝ => ‖u x‖ * ‖(0 : H) x‖) =ᵐ[volume] fun _ => (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℂ 2 volume] with x hx
        rw [hx]; simp
      rw [integral_congr_ae hae, integral_zero, norm_zero, mul_zero]
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      set c : ℝ := ‖v‖ / ‖u‖
      have hc_pos : 0 < c := div_pos hv_pos hu_pos
      have hpw : ∀ x : ℝ, ‖u x‖ * ‖v x‖ ≤
          (c / 2) * ‖u x‖ ^ 2 + (1 / (2 * c)) * ‖v x‖ ^ 2 := by
        intro x
        have hsq : 0 ≤ (c * ‖u x‖ - ‖v x‖) ^ 2 := sq_nonneg _
        have h2c : 0 < 2 * c := by linarith
        have hmul : (2 * c) * (‖u x‖ * ‖v x‖) ≤
            (2 * c) * ((c / 2) * ‖u x‖ ^ 2 + (1 / (2 * c)) * ‖v x‖ ^ 2) := by
          have : (2 * c) * ((c / 2) * ‖u x‖ ^ 2 + (1 / (2 * c)) * ‖v x‖ ^ 2) =
              c ^ 2 * ‖u x‖ ^ 2 + ‖v x‖ ^ 2 := by field_simp
          rw [this]
          nlinarith
        exact le_of_mul_le_mul_left hmul h2c
      have hle := integral_mono hint ((hu2.const_mul (c / 2)).add (hv2.const_mul (1 / (2 * c)))) hpw
      dsimp only [Pi.add_apply] at hle
      rw [integral_add (hu2.const_mul _) (hv2.const_mul _),
          integral_const_mul, integral_const_mul,
          ← l2_norm_sq_eq_integral u, ← l2_norm_sq_eq_integral v] at hle
      have heq : (c / 2) * ‖u‖ ^ 2 + (1 / (2 * c)) * ‖v‖ ^ 2 = ‖u‖ * ‖v‖ := by
        dsimp only [c]
        field_simp
        ring
      linarith

private lemma coeFn_multiply (a : BoundedContinuousFunction ℝ ℂ) (u : H) :
    (OMA.S_mo_52065.multiply a u : ℝ → ℂ) =ᵐ[volume] fun x => a x * u x := by
  unfold OMA.S_mo_52065.multiply
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℂ ℂ)
      ((a.memLp_top (μ := volume)).toLp a) u,
      (a.memLp_top (μ := volume)).coeFn_toLp] with x hx1 hx2
  simp only [ContinuousLinearMap.holderL_apply_apply] at *
  rw [hx1, hx2]
  rfl

private lemma multiply_one : OMA.S_mo_52065.multiply 1 = 1 := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [coeFn_multiply 1 u] with x hx
  simpa using hx

private lemma multiply_add (a b : BoundedContinuousFunction ℝ ℂ) :
    OMA.S_mo_52065.multiply (a + b) =
      OMA.S_mo_52065.multiply a + OMA.S_mo_52065.multiply b := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [coeFn_multiply (a + b) u, coeFn_multiply a u, coeFn_multiply b u,
      Lp.coeFn_add (OMA.S_mo_52065.multiply a u) (OMA.S_mo_52065.multiply b u)] with x h1 h2 h3 h4
  simp only [add_apply, Pi.add_apply, BoundedContinuousFunction.coe_add] at *
  rw [h1, h4, h2, h3, add_mul]

private noncomputable def schwartzToH (φ : SchwartzMap ℝ ℂ) : H :=
  φ.toLp 2 volume

private lemma coeFn_schwartzToH (φ : SchwartzMap ℝ ℂ) :
    (schwartzToH φ : ℝ → ℂ) =ᵐ[volume] φ :=
  φ.coeFn_toLp 2 volume

private lemma norm_le_of_inner_schwartz_le {u : H} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ φ : SchwartzMap ℝ ℂ, ‖inner ℂ u (schwartzToH φ)‖ ≤ C * ‖schwartzToH φ‖) :
    ‖u‖ ≤ C := by
  have hall : ∀ v : H, ‖inner ℂ u v‖ ≤ C * ‖v‖ := by
    have hclosed : IsClosed {v : H | ‖inner ℂ u v‖ ≤ C * ‖v‖} :=
      isClosed_le (continuous_const.inner continuous_id).norm (continuous_const.mul continuous_norm)
    intro v
    exact DenseRange.induction_on (p := fun v : H => ‖inner ℂ u v‖ ≤ C * ‖v‖)
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) v hclosed h
  have hu := hall u
  rw [inner_self_eq_norm_sq_to_K] at hu
  rw [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg u)] at hu
  by_cases hu0 : ‖u‖ = 0
  · linarith
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    nlinarith

private lemma not_isFredholm_of_orthogonal_weyl_seq (L : H →L[ℂ] H)
    (f : ℕ → H) (r : ℝ) (hr : 0 < r)
    (hnorm : ∀ n, ‖f n‖ = r)
    (horth : ∀ m n, m ≠ n → inner ℂ (f m) (f n) = 0)
    (htend : Tendsto (fun n => L (f n)) atTop (𝓝 0)) :
    ¬ L.IsFredholm := by
  intro hfred
  obtain ⟨pkg⟩ := hfred.nonempty_fredholmPackage
  let P₁ : H →L[ℂ] pkg.decDom.X₁ := pkg.decDom.proj
  let Q : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - pkg.decDom.X₁.subtypeL ∘L P₁
  have hQ_mem : ∀ x : H, Q x ∈ pkg.decDom.X₀ := by
    intro x
    rw [← Submodule.projectionOntoL_apply_eq_zero_iff pkg.decDom.isTopCompl]
    change P₁ (x - (P₁ x : H)) = 0
    rw [map_sub, Submodule.projectionOntoL_apply_left, sub_self]
  have hP1_tend : Tendsto (fun n => P₁ (f n)) atTop (𝓝 0) := by
    have hcont : Continuous (pkg.equiv.symm.toContinuousLinearMap ∘L
        pkg.decCodom.X₁.projectionOntoL pkg.decCodom.X₀ pkg.decCodom.isTopCompl) :=
      ContinuousLinearMap.continuous _
    have h0 := hcont.continuousAt.tendsto.comp htend
    simp only [Function.comp_def, map_zero] at h0
    refine h0.congr fun n => ?_
    have heq := congrArg (fun (T : H →L[ℂ] H) => T (f n)) pkg.eq_equiv
    simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        ContinuousLinearEquiv.coe_coe] at heq
    rw [heq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Submodule.coe_subtype, Submodule.projectionOntoL_apply_left]
    simp [P₁]
  have hP1_val_tend : Tendsto (fun n => (P₁ (f n) : H)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_subtype_val.tendsto (0 : pkg.decDom.X₁)).comp hP1_tend
  let q : ℕ → pkg.decDom.X₀ := fun n => ⟨Q (f n), hQ_mem (f n)⟩
  have hq_mem : ∀ n, q n ∈ Metric.closedBall (0 : pkg.decDom.X₀) (‖Q‖ * r) := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖Q (f n)‖ ≤ ‖Q‖ * r
    calc ‖Q (f n)‖ ≤ ‖Q‖ * ‖f n‖ := Q.le_opNorm (f n)
      _ = ‖Q‖ * r := by rw [hnorm n]
  have : FiniteDimensional ℂ pkg.decDom.X₀ := pkg.decDom.finite_X₀
  have hcomp : IsCompact (Metric.closedBall (0 : pkg.decDom.X₀) (‖Q‖ * r)) :=
    isCompact_closedBall 0 (‖Q‖ * r)
  obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hq_mem
  have hq_val_tend : Tendsto (fun k => Q (f (φ k))) atTop (𝓝 (y : H)) :=
    (continuous_subtype_val.tendsto y).comp hφ_tend
  have hf_sub_tend : Tendsto (fun k => f (φ k)) atTop (𝓝 (y : H)) := by
    have hadd := (hP1_val_tend.comp hφ_mono.tendsto_atTop).add hq_val_tend
    rw [zero_add] at hadd
    refine hadd.congr fun k => ?_
    simp [Q]
  have hcauchy : CauchySeq (fun k => f (φ k)) := hf_sub_tend.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy r hr
  have hlt : dist (f (φ N)) (f (φ (N + 1))) < r := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := (hφ_mono (Nat.lt_succ_self N)).ne
  have hdist_sq : dist (f (φ N)) (f (φ (N + 1))) ^ 2 = 2 * r ^ 2 := by
    rw [dist_eq_norm]
    have hsub := norm_sub_sq (𝕜 := ℂ) (f (φ N)) (f (φ (N + 1)))
    rw [horth (φ N) (φ (N + 1)) hne, map_zero, mul_zero, sub_zero, hnorm, hnorm] at hsub
    linarith
  have hge : r ^ 2 < 2 * r ^ 2 := by nlinarith
  have hle : dist (f (φ N)) (f (φ (N + 1))) ^ 2 < r ^ 2 := by
    nlinarith [dist_nonneg (x := f (φ N)) (y := f (φ (N + 1)))]
  linarith

/-! ### Part 1: Construct the smooth compactly supported symbol `a` -/

private noncomputable def bumpPlus : ContDiffBump (1 : ℝ) where
  rIn := 1 / 20
  rOut := 1 / 10
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def bumpMinus : ContDiffBump (-1 : ℝ) where
  rIn := 1 / 20
  rOut := 1 / 10
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def aReal (x : ℝ) : ℝ := bumpPlus x + bumpMinus x

private noncomputable def aFun (x : ℝ) : ℂ := (aReal x : ℂ)

private lemma bumpPlus_zero_of_le {x : ℝ} (hx : x ≤ 9 / 10) : bumpPlus x = 0 := by
  apply bumpPlus.zero_of_le_dist
  rw [Real.dist_eq]
  change (1 / 10 : ℝ) ≤ |x - 1|
  rw [abs_of_nonpos (by linarith)]
  linarith

private lemma bumpPlus_zero_of_ge {x : ℝ} (hx : 11 / 10 ≤ x) : bumpPlus x = 0 := by
  apply bumpPlus.zero_of_le_dist
  rw [Real.dist_eq]
  change (1 / 10 : ℝ) ≤ |x - 1|
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma bumpMinus_zero_of_ge {x : ℝ} (hx : -(9 / 10 : ℝ) ≤ x) : bumpMinus x = 0 := by
  apply bumpMinus.zero_of_le_dist
  rw [Real.dist_eq]
  change (1 / 10 : ℝ) ≤ |x - (-1)|
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma bumpMinus_zero_of_le {x : ℝ} (hx : x ≤ -(11 / 10 : ℝ)) : bumpMinus x = 0 := by
  apply bumpMinus.zero_of_le_dist
  rw [Real.dist_eq]
  change (1 / 10 : ℝ) ≤ |x - (-1)|
  rw [abs_of_nonpos (by linarith)]
  linarith

private lemma aReal_nonneg (x : ℝ) : 0 ≤ aReal x :=
  add_nonneg bumpPlus.nonneg bumpMinus.nonneg

private lemma aReal_le_one (x : ℝ) : aReal x ≤ 1 := by
  unfold aReal
  by_cases hx : x ≤ 0
  · rw [bumpPlus_zero_of_le (by linarith), zero_add]
    exact bumpMinus.le_one
  · rw [bumpMinus_zero_of_ge (by linarith), add_zero]
    exact bumpPlus.le_one

private lemma aReal_one : aReal 1 = 1 := by
  unfold aReal
  rw [bumpMinus_zero_of_ge (by norm_num), add_zero]
  exact bumpPlus.one_of_mem_closedBall (Metric.mem_closedBall_self bumpPlus.rIn_pos.le)

private lemma aReal_neg_one : aReal (-1) = 1 := by
  unfold aReal
  rw [bumpPlus_zero_of_le (by norm_num), zero_add]
  exact bumpMinus.one_of_mem_closedBall (Metric.mem_closedBall_self bumpMinus.rIn_pos.le)

private lemma aFun_contDiff : ContDiff ℝ ∞ aFun :=
  Complex.ofRealCLM.contDiff.comp (bumpPlus.contDiff.add bumpMinus.contDiff)

private lemma aFun_hasCompactSupport : HasCompactSupport aFun :=
  (bumpPlus.hasCompactSupport.add bumpMinus.hasCompactSupport).comp_left Complex.ofReal_zero

private noncomputable def aSym : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨aFun, aFun_contDiff.continuous⟩ 1 fun x y => by
    rw [dist_eq_norm]
    have hdiff : |aReal x - aReal y| ≤ 1 := by
      rw [abs_le]
      have hx0 := aReal_nonneg x
      have hx1 := aReal_le_one x
      have hy0 := aReal_nonneg y
      have hy1 := aReal_le_one y
      constructor <;> linarith
    change ‖(aReal x : ℂ) - (aReal y : ℂ)‖ ≤ 1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hdiff

private noncomputable def aSchwartz : SchwartzMap ℝ ℂ :=
  aFun_hasCompactSupport.toSchwartzMap aFun_contDiff

private noncomputable def aL2 : H := aSchwartz.toLp 2

private lemma coeFn_aL2 : (aL2 : ℝ → ℂ) =ᵐ[volume] aFun :=
  aSchwartz.coeFn_toLp 2 volume

private lemma aL2_norm_sq_le : ‖aL2‖ ^ 2 ≤ 4 / 10 := by
  rw [l2_norm_sq_eq_integral]
  have hae : (fun x : ℝ => ‖aL2 x‖ ^ 2) =ᵐ[volume] fun x => ‖aFun x‖ ^ 2 := by
    filter_upwards [coeFn_aL2] with x hx
    rw [hx]
  rw [integral_congr_ae hae]
  let S₁ : Set ℝ := Set.Icc (-(11 / 10 : ℝ)) (-(9 / 10 : ℝ))
  let S₂ : Set ℝ := Set.Icc (9 / 10 : ℝ) (11 / 10 : ℝ)
  have hpw : ∀ x : ℝ, ‖aFun x‖ ^ 2 ≤ S₁.indicator (fun _ => (1 : ℝ)) x +
      S₂.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases h1 : x ∈ S₁
    · rw [Set.indicator_of_mem h1]
      have h0 : 0 ≤ S₂.indicator (fun _ => (1 : ℝ)) x :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) x
      have ha : ‖aFun x‖ ≤ 1 := by
        rw [aFun, Complex.norm_real, Real.norm_of_nonneg (aReal_nonneg x)]
        exact aReal_le_one x
      nlinarith [norm_nonneg (aFun x)]
    · by_cases h2 : x ∈ S₂
      · rw [Set.indicator_of_mem h2]
        have h0 : 0 ≤ S₁.indicator (fun _ => (1 : ℝ)) x :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) x
        have ha : ‖aFun x‖ ≤ 1 := by
          rw [aFun, Complex.norm_real, Real.norm_of_nonneg (aReal_nonneg x)]
          exact aReal_le_one x
        nlinarith [norm_nonneg (aFun x)]
      · have hzero : aReal x = 0 := by
          unfold aReal
          have hm : bumpMinus x = 0 := by
            simp only [S₁, Set.mem_Icc, not_and_or, not_le] at h1
            rcases h1 with hlt | hgt
            · exact bumpMinus_zero_of_le hlt.le
            · exact bumpMinus_zero_of_ge hgt.le
          have hp : bumpPlus x = 0 := by
            simp only [S₂, Set.mem_Icc, not_and_or, not_le] at h2
            rcases h2 with hlt | hgt
            · exact bumpPlus_zero_of_le hlt.le
            · exact bumpPlus_zero_of_ge hgt.le
          rw [hp, hm, add_zero]
        rw [aFun, hzero, Complex.ofReal_zero, norm_zero, zero_pow two_ne_zero]
        exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  have hint1 : Integrable (S₁.indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const (by simp [S₁])).integrable_indicator measurableSet_Icc
  have hint2 : Integrable (S₂.indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const (by simp [S₂])).integrable_indicator measurableSet_Icc
  have hint_a : Integrable (fun x : ℝ => ‖aFun x‖ ^ 2) volume :=
    (aFun_contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (aFun_hasCompactSupport.norm.comp_left (zero_pow two_ne_zero))
  have hle := integral_mono hint_a (hint1.add hint2) hpw
  dsimp only [Pi.add_apply] at hle
  rw [integral_add hint1 hint2, integral_indicator_const (1 : ℝ) measurableSet_Icc,
      integral_indicator_const (1 : ℝ) measurableSet_Icc] at hle
  simp only [Real.volume_real_Icc, smul_eq_mul, mul_one] at hle
  norm_num at hle
  linarith

/-! ### Part 2: Prove `IsUnit (operator aSym)` by Neumann series -/

private lemma multiply_aSym_integrable (u : H) :
    Integrable (OMA.S_mo_52065.multiply aSym u : ℝ → ℂ) volume ∧
      ∫ x : ℝ, ‖(OMA.S_mo_52065.multiply aSym u) x‖ ∂volume ≤ ‖aL2‖ * ‖u‖ := by
  have hae : (fun x : ℝ => ‖(OMA.S_mo_52065.multiply aSym u) x‖) =ᵐ[volume]
      fun x => ‖aL2 x‖ * ‖u x‖ := by
    filter_upwards [coeFn_multiply aSym u, coeFn_aL2] with x hx1 hx2
    rw [hx1, hx2, norm_mul]
    rfl
  obtain ⟨hint_prod, hle_prod⟩ := integral_mul_norm_le_l2 aL2 u
  have hint_norm : Integrable (fun x : ℝ => ‖(OMA.S_mo_52065.multiply aSym u) x‖) volume :=
    hint_prod.congr hae.symm
  have hint : Integrable (OMA.S_mo_52065.multiply aSym u : ℝ → ℂ) volume :=
    (integrable_norm_iff (Lp.aestronglyMeasurable _)).mp hint_norm
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae hae]
  exact hle_prod

private lemma inner_fourierInv_schwartz_eq {g : H} (hg : Integrable (g : ℝ → ℂ) volume)
    (ψ : SchwartzMap ℝ ℂ) :
    inner ℂ (F.symm g) (schwartzToH ψ) =
      ∫ x : ℝ, inner ℂ (𝓕⁻ (g : ℝ → ℂ) x) (ψ x) ∂volume := by
  have h2 : inner ℂ (F.symm g) (schwartzToH ψ) = inner ℂ g (schwartzToH (𝓕 ψ)) := by
    have hmap := F.inner_map_map (F.symm g) (schwartzToH ψ)
    rw [F.apply_symm_apply] at hmap
    rw [← hmap]
    congr 1
    exact SchwartzMap.toLp_fourier_eq ψ
  have h3 : inner ℂ g (schwartzToH (𝓕 ψ)) = ∫ ξ : ℝ, inner ℂ (g ξ) (𝓕 (ψ : ℝ → ℂ) ξ) ∂volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_schwartzToH (𝓕 ψ)] with ξ hξ
    rw [hξ, SchwartzMap.fourier_coe]
  have h4 : ∫ ξ : ℝ, inner ℂ (g ξ) (𝓕 (ψ : ℝ → ℂ) ξ) ∂volume =
      ∫ x : ℝ, inner ℂ (𝓕⁻ (g : ℝ → ℂ) x) (ψ x) ∂volume := by
    have hsesq := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
      (innerSL ℂ) (e := Real.fourierChar) (μ := volume) (ν := volume)
      (L := -(innerₗ ℝ)) Real.continuous_fourierChar continuous_inner.neg hg ψ.integrable
    simpa [Real.fourier_eq, Real.fourierInv_eq, FourierTransform.fourier,
      FourierTransformInv.fourierInv, VectorFourier.fourierIntegral, mul_comm] using hsesq.symm
  rw [h2, h3, h4]

private noncomputable def mulASym (φ : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  HasCompactSupport.toSchwartzMap (f := fun x => aFun x * φ x)
    (aFun_hasCompactSupport.mul_right)
    (aFun_contDiff.mul φ.smooth')

private lemma mulASym_apply (φ : SchwartzMap ℝ ℂ) (x : ℝ) :
    mulASym φ x = aFun x * φ x := rfl

private lemma inner_multiply_aSym_eq (u : H) (φ : SchwartzMap ℝ ℂ) :
    inner ℂ (OMA.S_mo_52065.multiply aSym u) (schwartzToH φ) =
      inner ℂ u (schwartzToH (mulASym φ)) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_multiply aSym u, coeFn_schwartzToH φ,
      coeFn_schwartzToH (mulASym φ)] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, mulASym_apply]
  have ha : aSym x = aFun x := rfl
  have hstar : star (aFun x) = aFun x := by
    unfold aFun
    exact Complex.conj_ofReal (aReal x)
  rw [ha, RCLike.inner_apply, RCLike.inner_apply]
  simp only [starRingEnd_apply, star_mul', hstar]
  ring

private lemma continuous_fourierInv_of_integrable {g : ℝ → ℂ} (hg : Integrable g volume) :
    Continuous (𝓕⁻ g) := by
  have h : 𝓕⁻ g = fun x => 𝓕 g (-x) := by
    ext x; exact Real.fourierInv_eq_fourier_neg g x
  rw [h]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hg).comp continuous_neg

private lemma norm_fourierInv_le_integral_norm (g : ℝ → ℂ) (x : ℝ) :
    ‖𝓕⁻ g x‖ ≤ ∫ ξ : ℝ, ‖g ξ‖ ∂volume :=
  VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (-innerₗ ℝ) g x

private lemma norm_integral_inner_fourierInv_le {g : ℝ → ℂ} (hg : Integrable g volume)
    (φ : SchwartzMap ℝ ℂ) :
    ‖∫ x : ℝ, inner ℂ (𝓕⁻ g x) (mulASym φ x) ∂volume‖ ≤
      (∫ ξ : ℝ, ‖g ξ‖ ∂volume) * ∫ x : ℝ, ‖aFun x‖ * ‖φ x‖ ∂volume := by
  have hpw : ∀ x : ℝ, ‖inner ℂ (𝓕⁻ g x) (mulASym φ x)‖ ≤
      (∫ ξ : ℝ, ‖g ξ‖ ∂volume) * (‖aFun x‖ * ‖φ x‖) := by
    intro x
    calc ‖inner ℂ (𝓕⁻ g x) (mulASym φ x)‖
        ≤ ‖𝓕⁻ g x‖ * ‖mulASym φ x‖ := norm_inner_le_norm _ _
      _ = ‖𝓕⁻ g x‖ * (‖aFun x‖ * ‖φ x‖) := by rw [mulASym_apply, norm_mul]
      _ ≤ (∫ ξ : ℝ, ‖g ξ‖ ∂volume) * (‖aFun x‖ * ‖φ x‖) :=
          mul_le_mul_of_nonneg_right (norm_fourierInv_le_integral_norm g x)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hint_af : Integrable (fun x : ℝ => ‖aFun x‖ * ‖φ x‖) volume :=
    (aFun_contDiff.continuous.norm.mul φ.continuous.norm).integrable_of_hasCompactSupport
      aFun_hasCompactSupport.norm.mul_right
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ‖inner ℂ (𝓕⁻ g x) (mulASym φ x)‖) volume :=
    ((continuous_fourierInv_of_integrable hg).inner (mulASym φ).continuous).norm.aestronglyMeasurable
  have hint_inner : Integrable (fun x : ℝ => ‖inner ℂ (𝓕⁻ g x) (mulASym φ x)‖) volume :=
    Integrable.mono' (hint_af.const_mul (∫ ξ : ℝ, ‖g ξ‖ ∂volume)) hmeas
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpw x)
  calc ‖∫ x : ℝ, inner ℂ (𝓕⁻ g x) (mulASym φ x) ∂volume‖
      ≤ ∫ x : ℝ, ‖inner ℂ (𝓕⁻ g x) (mulASym φ x)‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, (∫ ξ : ℝ, ‖g ξ‖ ∂volume) * (‖aFun x‖ * ‖φ x‖) ∂volume :=
        integral_mono hint_inner (hint_af.const_mul _) hpw
    _ = (∫ ξ : ℝ, ‖g ξ‖ ∂volume) * ∫ x : ℝ, ‖aFun x‖ * ‖φ x‖ ∂volume := integral_const_mul _ _

private lemma integral_aFun_mul_schwartz_le (φ : SchwartzMap ℝ ℂ) :
    ∫ x : ℝ, ‖aFun x‖ * ‖φ x‖ ∂volume ≤ ‖aL2‖ * ‖schwartzToH φ‖ := by
  obtain ⟨_, hle_prod⟩ := integral_mul_norm_le_l2 aL2 (schwartzToH φ)
  have hae_prod : (fun x : ℝ => ‖aFun x‖ * ‖φ x‖) =ᵐ[volume]
      fun x => ‖aL2 x‖ * ‖(schwartzToH φ) x‖ := by
    filter_upwards [coeFn_aL2, coeFn_schwartzToH φ] with x hx1 hx2
    rw [hx1, hx2]
  rw [integral_congr_ae hae_prod]
  exact hle_prod

private lemma norm_multiply_aSym_fourierInv_le {g : H} (hg : Integrable (g : ℝ → ℂ) volume) :
    ‖OMA.S_mo_52065.multiply aSym (F.symm g)‖ ≤
      ‖aL2‖ * ∫ ξ : ℝ, ‖g ξ‖ ∂volume := by
  have hC : 0 ≤ ‖aL2‖ * ∫ ξ : ℝ, ‖g ξ‖ ∂volume :=
    mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  refine norm_le_of_inner_schwartz_le hC fun φ => ?_
  rw [inner_multiply_aSym_eq (F.symm g) φ, inner_fourierInv_schwartz_eq hg (mulASym φ)]
  set I : ℝ := ∫ ξ : ℝ, ‖g ξ‖ ∂volume
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have h1 : ‖∫ x : ℝ, inner ℂ (𝓕⁻ (g : ℝ → ℂ) x) (mulASym φ x) ∂volume‖ ≤
      I * ∫ x : ℝ, ‖aFun x‖ * ‖φ x‖ ∂volume :=
    norm_integral_inner_fourierInv_le hg φ
  have h2 : I * ∫ x : ℝ, ‖aFun x‖ * ‖φ x‖ ∂volume ≤ I * (‖aL2‖ * ‖schwartzToH φ‖) :=
    mul_le_mul_of_nonneg_left (integral_aFun_mul_schwartz_le φ) hI
  have h3 : I * (‖aL2‖ * ‖schwartzToH φ‖) = (‖aL2‖ * I) * ‖schwartzToH φ‖ := by
    ring
  exact (h1.trans h2).trans_eq h3

private lemma isUnit_operator_aSym : IsUnit (OMA.S_mo_52065.operator aSym) := by
  unfold OMA.S_mo_52065.operator
  set T : H →L[ℂ] H :=
    OMA.S_mo_52065.multiply aSym ∘L F.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      OMA.S_mo_52065.multiply aSym ∘L F.toContinuousLinearEquiv.toContinuousLinearMap
  have hT_lt : ‖T‖ < 1 := by
    have hle : ‖T‖ ≤ 4 / 10 := by
      refine ContinuousLinearMap.opNorm_le_bound T (by norm_num) fun f => ?_
      have hTf : T f = OMA.S_mo_52065.multiply aSym (F.symm (OMA.S_mo_52065.multiply aSym (F f))) := by
        rfl
      rw [hTf]
      obtain ⟨hg_int, hg_bd⟩ := multiply_aSym_integrable (F f)
      have h1 := norm_multiply_aSym_fourierInv_le hg_int
      have h2 : ‖aL2‖ * ∫ ξ : ℝ, ‖(OMA.S_mo_52065.multiply aSym (F f)) ξ‖ ∂volume ≤
          ‖aL2‖ ^ 2 * ‖f‖ := by
        calc ‖aL2‖ * ∫ ξ : ℝ, ‖(OMA.S_mo_52065.multiply aSym (F f)) ξ‖ ∂volume
            ≤ ‖aL2‖ * (‖aL2‖ * ‖F f‖) :=
              mul_le_mul_of_nonneg_left hg_bd (norm_nonneg _)
          _ = ‖aL2‖ ^ 2 * ‖f‖ := by
              rw [F.norm_map f]; ring
      calc ‖OMA.S_mo_52065.multiply aSym (F.symm (OMA.S_mo_52065.multiply aSym (F f)))‖
          ≤ ‖aL2‖ ^ 2 * ‖f‖ := h1.trans h2
        _ ≤ (4 / 10 : ℝ) * ‖f‖ := mul_le_mul_of_nonneg_right aL2_norm_sq_le (norm_nonneg f)
    linarith
  exact isUnit_one_sub_of_norm_lt_one hT_lt

/-! ### Part 3: Prove `¬ (operator (clip aSym)).IsFredholm` via a Weyl sequence -/

private noncomputable def bSym : BoundedContinuousFunction ℝ ℂ :=
  1 - OMA.S_mo_52065.clip aSym

private lemma bSym_zero_of_abs_ge_one {x : ℝ} (hx : 1 ≤ |x|) : bSym x = 0 := by
  unfold bSym OMA.S_mo_52065.clip
  simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_one,
    Pi.sub_apply, Pi.one_apply, BoundedContinuousFunction.coe_compContinuous,
    Function.comp_apply, ContinuousMap.coe_mk]
  rcases le_or_gt 1 x with hge | hlt
  · have hclamp : max (-1 : ℝ) (min 1 x) = 1 := by
      rw [min_eq_left hge, max_eq_right (by norm_num)]
    rw [hclamp]
    change (1 : ℂ) - aFun 1 = 0
    rw [aFun, aReal_one, Complex.ofReal_one, sub_self]
  · have hle : x ≤ -1 := by
      rcases abs_cases x with ⟨habs, _⟩ | ⟨habs, _⟩ <;> linarith
    have hclamp : max (-1 : ℝ) (min 1 x) = -1 := by
      rw [min_eq_right (by linarith), max_eq_left hle]
    rw [hclamp]
    change (1 : ℂ) - aFun (-1) = 0
    rw [aFun, aReal_neg_one, Complex.ofReal_one, sub_self]

private lemma norm_bSym_le_one (x : ℝ) : ‖bSym x‖ ≤ 1 := by
  unfold bSym OMA.S_mo_52065.clip
  simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_one,
    Pi.sub_apply, Pi.one_apply, BoundedContinuousFunction.coe_compContinuous,
    Function.comp_apply, ContinuousMap.coe_mk]
  set y := max (-1 : ℝ) (min 1 x)
  change ‖(1 : ℂ) - (aReal y : ℂ)‖ ≤ 1
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [aReal_le_one y])]
  linarith [aReal_nonneg y]

private lemma operator_clip_eq :
    OMA.S_mo_52065.operator (OMA.S_mo_52065.clip aSym) =
      OMA.S_mo_52065.multiply bSym +
        (F.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          OMA.S_mo_52065.multiply bSym ∘L F.toContinuousLinearEquiv.toContinuousLinearMap) -
        (OMA.S_mo_52065.multiply bSym ∘L
          F.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          OMA.S_mo_52065.multiply bSym ∘L F.toContinuousLinearEquiv.toContinuousLinearMap) := by
  have hmc : OMA.S_mo_52065.multiply (OMA.S_mo_52065.clip aSym) =
      1 - OMA.S_mo_52065.multiply bSym := by
    have hsum : OMA.S_mo_52065.clip aSym + bSym = 1 := by
      simp [bSym]
    have hmul := multiply_add (OMA.S_mo_52065.clip aSym) bSym
    rw [hsum, multiply_one] at hmul
    exact eq_sub_of_add_eq hmul.symm
  unfold OMA.S_mo_52065.operator
  rw [hmc]
  ext1 u
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    map_sub, F.symm_apply_apply]
  abel

private noncomputable def psiBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def psiFun (x : ℝ) : ℂ := (psiBump x : ℂ)

private lemma psiFun_contDiff : ContDiff ℝ ∞ psiFun :=
  Complex.ofRealCLM.contDiff.comp psiBump.contDiff

private lemma psiFun_hasCompactSupport : HasCompactSupport psiFun :=
  psiBump.hasCompactSupport.comp_left Complex.ofReal_zero

private noncomputable def psiSchwartz : SchwartzMap ℝ ℂ :=
  psiFun_hasCompactSupport.toSchwartzMap psiFun_contDiff

private noncomputable def psiL2 : H := psiSchwartz.toLp 2

private lemma coeFn_psiL2 : (psiL2 : ℝ → ℂ) =ᵐ[volume] psiFun :=
  psiSchwartz.coeFn_toLp 2 volume

private lemma psi_norm_pos : 0 < ‖psiL2‖ := by
  have hsq : 0 < ‖psiL2‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    have hae : (fun x : ℝ => ‖psiL2 x‖ ^ 2) =ᵐ[volume] fun x => ‖psiFun x‖ ^ 2 := by
      filter_upwards [coeFn_psiL2] with x hx
      rw [hx]
    rw [integral_congr_ae hae]
    let I : Set ℝ := Set.Icc (5 / 4 : ℝ) (7 / 4 : ℝ)
    have hint_I : Integrable (I.indicator (fun _ => (1 : ℝ))) volume :=
      (integrableOn_const (by simp [I])).integrable_indicator measurableSet_Icc
    have hint_p : Integrable (fun x : ℝ => ‖psiFun x‖ ^ 2) volume :=
      (psiFun_contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (psiFun_hasCompactSupport.norm.comp_left (zero_pow two_ne_zero))
    have hpw : ∀ x : ℝ, I.indicator (fun _ => (1 : ℝ)) x ≤ ‖psiFun x‖ ^ 2 := by
      intro x
      by_cases hx : x ∈ I
      · rw [Set.indicator_of_mem hx]
        have hmem : x ∈ Metric.closedBall (3 / 2 : ℝ) psiBump.rIn := by
          rw [Metric.mem_closedBall, Real.dist_eq]
          change |x - 3 / 2| ≤ 1 / 4
          simp only [I, Set.mem_Icc] at hx
          rw [abs_le]
          constructor <;> linarith
        rw [psiFun, psiBump.one_of_mem_closedBall hmem, Complex.ofReal_one, norm_one, one_pow]
      · rw [Set.indicator_of_notMem hx]
        exact sq_nonneg _
    have hle := integral_mono hint_I hint_p hpw
    rw [integral_indicator_const (1 : ℝ) measurableSet_Icc] at hle
    simp only [Real.volume_real_Icc, smul_eq_mul, mul_one] at hle
    norm_num at hle
    linarith
  nlinarith [norm_nonneg psiL2]

private noncomputable def weylFun (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * ((n + 2 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I) *
    psiFun (x - 2 * ((n + 2 : ℕ) : ℝ))

private lemma weylFun_contDiff (n : ℕ) : ContDiff ℝ ∞ (weylFun n) := by
  unfold weylFun
  have h1 : ContDiff ℝ ∞ (fun x : ℝ =>
      Complex.exp (((2 * Real.pi * ((n + 2 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I)) := by
    have hlin : ContDiff ℝ ∞ (fun x : ℝ =>
        ((2 * Real.pi * ((n + 2 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
    exact Complex.contDiff_exp.comp hlin
  have h2 : ContDiff ℝ ∞ (fun x : ℝ => psiFun (x - 2 * ((n + 2 : ℕ) : ℝ))) :=
    psiFun_contDiff.comp (contDiff_id.sub contDiff_const)
  exact h1.mul h2

private lemma weylFun_hasCompactSupport (n : ℕ) : HasCompactSupport (weylFun n) := by
  unfold weylFun
  have htr : HasCompactSupport (fun x : ℝ => psiFun (x - 2 * ((n + 2 : ℕ) : ℝ))) :=
    psiFun_hasCompactSupport.comp_homeomorph (Homeomorph.subRight (2 * ((n + 2 : ℕ) : ℝ)))
  exact htr.mul_left

private noncomputable def weylSchwartz (n : ℕ) : SchwartzMap ℝ ℂ :=
  (weylFun_hasCompactSupport n).toSchwartzMap (weylFun_contDiff n)

private noncomputable def weylL2 (n : ℕ) : H := (weylSchwartz n).toLp 2

private lemma coeFn_weylL2 (n : ℕ) : (weylL2 n : ℝ → ℂ) =ᵐ[volume] weylFun n :=
  (weylSchwartz n).coeFn_toLp 2 volume

private lemma weylFun_zero_outside (n : ℕ) {x : ℝ}
    (hx : ¬ (2 * ((n + 2 : ℕ) : ℝ) + 1 < x ∧ x < 2 * ((n + 2 : ℕ) : ℝ) + 2)) :
    weylFun n x = 0 := by
  unfold weylFun psiFun
  have hzero : psiBump (x - 2 * ((n + 2 : ℕ) : ℝ)) = 0 := by
    apply psiBump.zero_of_le_dist
    rw [Real.dist_eq]
    change (1 / 2 : ℝ) ≤ |x - 2 * ((n + 2 : ℕ) : ℝ) - 3 / 2|
    rw [not_and_or, not_lt, not_lt] at hx
    rcases hx with hle | hge
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  rw [hzero, Complex.ofReal_zero, mul_zero]

private lemma weyl_norm_eq (n : ℕ) :
    ‖weylL2 n‖ = ‖psiL2‖ := by
  have hsq : ‖weylL2 n‖ ^ 2 = ‖psiL2‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
    have hae1 : (fun x : ℝ => ‖weylL2 n x‖ ^ 2) =ᵐ[volume]
        fun x => ‖psiFun (x - 2 * ((n + 2 : ℕ) : ℝ))‖ ^ 2 := by
      filter_upwards [coeFn_weylL2 n] with x hx
      rw [hx]
      unfold weylFun
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hae2 : (fun x : ℝ => ‖psiL2 x‖ ^ 2) =ᵐ[volume]
        fun x => ‖psiFun x‖ ^ 2 := by
      filter_upwards [coeFn_psiL2] with x hx
      rw [hx]
    rw [integral_congr_ae hae1, integral_congr_ae hae2]
    exact integral_sub_right_eq_self (fun y : ℝ => ‖psiFun y‖ ^ 2) (2 * ((n + 2 : ℕ) : ℝ))
  nlinarith [norm_nonneg (weylL2 n), norm_nonneg psiL2]

private lemma weyl_orth {m n : ℕ} (hmn : m ≠ n) :
    inner ℂ (weylL2 m) (weylL2 n) = 0 := by
  rw [L2.inner_def]
  have hae : (fun x : ℝ => inner ℂ (weylL2 m x) (weylL2 n x)) =ᵐ[volume]
      fun _ => (0 : ℂ) := by
    filter_upwards [coeFn_weylL2 m, coeFn_weylL2 n] with x hxm hxn
    rw [hxm, hxn]
    by_cases hm : 2 * ((m + 2 : ℕ) : ℝ) + 1 < x ∧ x < 2 * ((m + 2 : ℕ) : ℝ) + 2
    · have hn : ¬ (2 * ((n + 2 : ℕ) : ℝ) + 1 < x ∧ x < 2 * ((n + 2 : ℕ) : ℝ) + 2) := by
        rintro ⟨hn1, hn2⟩
        have hlt1 : 2 * ((m + 2 : ℕ) : ℝ) + 1 < 2 * ((n + 2 : ℕ) : ℝ) + 2 := hm.1.trans hn2
        have hlt2 : 2 * ((n + 2 : ℕ) : ℝ) + 1 < 2 * ((m + 2 : ℕ) : ℝ) + 2 := hn1.trans hm.2
        have hm_le_n : m ≤ n := by
          have : (m : ℝ) < (n : ℝ) + 1 := by push_cast at hlt1; linarith
          have h2 : (m : ℤ) < (n : ℤ) + 1 := by exact_mod_cast this
          omega
        have hn_le_m : n ≤ m := by
          have : (n : ℝ) < (m : ℝ) + 1 := by push_cast at hlt2; linarith
          have h2 : (n : ℤ) < (m : ℤ) + 1 := by exact_mod_cast this
          omega
        exact hmn (le_antisymm hm_le_n hn_le_m)
      rw [weylFun_zero_outside n hn, inner_zero_right]
    · rw [weylFun_zero_outside m hm, inner_zero_left]
  rw [integral_congr_ae hae, integral_zero]

private lemma multiply_bSym_weyl_eq_zero (n : ℕ) :
    OMA.S_mo_52065.multiply bSym (weylL2 n) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_multiply bSym (weylL2 n),
      coeFn_weylL2 n, Lp.coeFn_zero ℂ 2 volume] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  by_cases hx : 1 ≤ x
  · have habs : 1 ≤ |x| := hx.trans (le_abs_self x)
    rw [bSym_zero_of_abs_ge_one habs, zero_mul]
    rfl
  · have hout : ¬ (2 * ((n + 2 : ℕ) : ℝ) + 1 < x ∧ x < 2 * ((n + 2 : ℕ) : ℝ) + 2) := by
      intro h
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast at h
      linarith
    rw [weylFun_zero_outside n hout, mul_zero]
    rfl

private lemma norm_fourier_weyl_eq (n : ℕ) (ξ : ℝ) :
    ‖(𝓕 (weylSchwartz n)) ξ‖ = ‖(𝓕 psiSchwartz) (ξ - ((n + 2 : ℕ) : ℝ))‖ := by
  set k : ℝ := ((n + 2 : ℕ) : ℝ)
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
      Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have h1 : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • (weylSchwartz n : ℝ → ℂ) v) =
      Complex.exp (((2 * Real.pi * (k - ξ) * (2 * k) : ℝ) : ℂ) * Complex.I) *
        ∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * y * (ξ - k)) * Complex.I) • (psiSchwartz : ℝ → ℂ) y := by
    have hsub : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • (weylSchwartz n : ℝ → ℂ) v) =
        ∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * (y + 2 * k) * ξ) * Complex.I) •
          (weylSchwartz n : ℝ → ℂ) (y + 2 * k) := by
      exact (integral_add_right_eq_self
        (fun v => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • (weylSchwartz n : ℝ → ℂ) v)
        (2 * k)).symm
    rw [hsub, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change Complex.exp (↑(-2 * Real.pi * (y + 2 * k) * ξ) * Complex.I) *
        (Complex.exp (↑(2 * Real.pi * k * (y + 2 * k)) * Complex.I) * psiFun (y + 2 * k - 2 * k)) =
      Complex.exp (↑(2 * Real.pi * (k - ξ) * (2 * k)) * Complex.I) *
        (Complex.exp (↑(-2 * Real.pi * y * (ξ - k)) * Complex.I) * psiFun y)
    rw [add_sub_cancel_right, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma tendsto_multiply_bSym_fourier_weyl :
    Tendsto (fun n : ℕ => OMA.S_mo_52065.multiply bSym (F (weylL2 n)))
      atTop (𝓝 0) := by
  let fψ : SchwartzMap ℝ ℂ := 𝓕 psiSchwartz
  obtain ⟨C, hC⟩ := fψ.decay' 1 0
  have hC_nonneg : 0 ≤ C := by
    have h0 := hC 0
    have hnn : 0 ≤ ‖(0 : ℝ)‖ ^ 1 * ‖iteratedFDeriv ℝ 0 fψ 0‖ := by positivity
    exact hnn.trans h0
  have hbd : ∀ n : ℕ,
      ‖OMA.S_mo_52065.multiply bSym (F (weylL2 n))‖ ≤
        Real.sqrt 2 * C / ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hsq : ‖OMA.S_mo_52065.multiply bSym (F (weylL2 n))‖ ^ 2 ≤
        2 * (C / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [l2_norm_sq_eq_integral]
      have hF : F (weylL2 n) = (𝓕 (weylSchwartz n)).toLp 2 :=
        SchwartzMap.toLp_fourier_eq (weylSchwartz n)
      have hae : (fun ξ : ℝ => ‖(OMA.S_mo_52065.multiply bSym (F (weylL2 n))) ξ‖ ^ 2) =ᵐ[volume]
          fun ξ => ‖bSym ξ‖ ^ 2 * ‖(𝓕 (weylSchwartz n)) ξ‖ ^ 2 := by
        filter_upwards [coeFn_multiply bSym (F (weylL2 n)),
            (𝓕 (weylSchwartz n)).coeFn_toLp 2 volume] with ξ hξ1 hξ2
        rw [hξ1, hF, hξ2, norm_mul, mul_pow]
      rw [integral_congr_ae hae]
      let J : Set ℝ := Set.Icc (-1 : ℝ) 1
      have hpw : ∀ ξ : ℝ, ‖bSym ξ‖ ^ 2 * ‖(𝓕 (weylSchwartz n)) ξ‖ ^ 2 ≤
          J.indicator (fun _ => (C / ((n + 1 : ℕ) : ℝ)) ^ 2) ξ := by
        intro ξ
        by_cases hξ : ξ ∈ J
        · rw [Set.indicator_of_mem hξ]
          have hb1 : ‖bSym ξ‖ ^ 2 ≤ 1 := by
            have := norm_bSym_le_one ξ
            nlinarith [norm_nonneg (bSym ξ)]
          have hξ_abs : ξ ≤ 1 := (Set.mem_Icc.mp hξ).2
          have ht_ge : ((n + 1 : ℕ) : ℝ) ≤ |ξ - ((n + 2 : ℕ) : ℝ)| := by
            have h1 : (n + 1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) - ξ := by push_cast; linarith
            have h2 : ((n + 2 : ℕ) : ℝ) - ξ ≤ |ξ - ((n + 2 : ℕ) : ℝ)| := by
              rw [abs_sub_comm]
              exact le_abs_self _
            exact_mod_cast h1.trans h2
          have ht_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
          have hdec : ‖ξ - ((n + 2 : ℕ) : ℝ)‖ * ‖fψ (ξ - ((n + 2 : ℕ) : ℝ))‖ ≤ C := by
            have h := hC (ξ - ((n + 2 : ℕ) : ℝ))
            rw [pow_one, norm_iteratedFDeriv_zero] at h
            exact h
          have hf_le : ‖(𝓕 (weylSchwartz n)) ξ‖ ≤ C / ((n + 1 : ℕ) : ℝ) := by
            rw [norm_fourier_weyl_eq n ξ, le_div_iff₀ ht_pos]
            calc ‖fψ (ξ - ((n + 2 : ℕ) : ℝ))‖ * ((n + 1 : ℕ) : ℝ)
                ≤ ‖fψ (ξ - ((n + 2 : ℕ) : ℝ))‖ * ‖ξ - ((n + 2 : ℕ) : ℝ)‖ := by
                  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using ht_ge) (norm_nonneg _)
              _ = ‖ξ - ((n + 2 : ℕ) : ℝ)‖ * ‖fψ (ξ - ((n + 2 : ℕ) : ℝ))‖ := mul_comm _ _
              _ ≤ C := hdec
          have hfsq : ‖(𝓕 (weylSchwartz n)) ξ‖ ^ 2 ≤ (C / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
            have hnn : 0 ≤ ‖(𝓕 (weylSchwartz n)) ξ‖ := norm_nonneg _
            nlinarith
          nlinarith [sq_nonneg ‖(𝓕 (weylSchwartz n)) ξ‖]
        · rw [Set.indicator_of_notMem hξ]
          have habs : 1 ≤ |ξ| := by
            simp only [J, Set.mem_Icc, not_and_or, not_le] at hξ
            rcases hξ with hlt | hgt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [bSym_zero_of_abs_ge_one habs, norm_zero, zero_pow two_ne_zero, zero_mul]
      have hint_J : Integrable (J.indicator (fun _ => (C / ((n + 1 : ℕ) : ℝ)) ^ 2)) volume :=
        (integrableOn_const (by simp [J])).integrable_indicator measurableSet_Icc
      have hint_lhs : Integrable (fun ξ : ℝ => ‖bSym ξ‖ ^ 2 * ‖(𝓕 (weylSchwartz n)) ξ‖ ^ 2) volume := by
        refine Integrable.mono' hint_J ?_ ?_
        · exact (bSym.continuous.norm.pow 2).aestronglyMeasurable.mul
            ((𝓕 (weylSchwartz n)).continuous.norm.pow 2).aestronglyMeasurable
        · filter_upwards with ξ
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          exact hpw ξ
      have hle := integral_mono hint_lhs hint_J hpw
      rw [integral_indicator_const _ measurableSet_Icc] at hle
      simp only [Real.volume_real_Icc, smul_eq_mul] at hle
      norm_num at hle
      push_cast
      exact hle
    have hgoal_nn : 0 ≤ Real.sqrt 2 * C / ((n + 1 : ℕ) : ℝ) := by positivity
    have hgoal_sq : (Real.sqrt 2 * C / ((n + 1 : ℕ) : ℝ)) ^ 2 =
        2 * (C / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), div_pow]
      ring
    nlinarith [norm_nonneg (OMA.S_mo_52065.multiply bSym (F (weylL2 n)))]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) hbd ?_
  have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hmul := hinv.const_mul (Real.sqrt 2 * C)
  rw [mul_zero] at hmul
  simpa [div_eq_mul_inv] using hmul

private lemma operator_clip_apply_of_mul_zero (u : H)
    (hu : OMA.S_mo_52065.multiply bSym u = 0) :
    ((ContinuousLinearMap.id ℂ H - OMA.S_mo_52065.multiply bSym) ∘L
        F.symm.toContinuousLinearEquiv.toContinuousLinearMap)
        (OMA.S_mo_52065.multiply bSym (F u)) =
      OMA.S_mo_52065.operator (OMA.S_mo_52065.clip aSym) u := by
  rw [operator_clip_eq]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [hu, zero_add]

private lemma not_isFredholm_operator_clip :
    ¬ (OMA.S_mo_52065.operator (OMA.S_mo_52065.clip aSym)).IsFredholm := by
  refine not_isFredholm_of_orthogonal_weyl_seq
    (OMA.S_mo_52065.operator (OMA.S_mo_52065.clip aSym))
    weylL2 ‖psiL2‖ psi_norm_pos weyl_norm_eq (fun _ _ h => weyl_orth h) ?_
  have h2 : Tendsto (fun n : ℕ =>
      ((ContinuousLinearMap.id ℂ H - OMA.S_mo_52065.multiply bSym) ∘L
        F.symm.toContinuousLinearEquiv.toContinuousLinearMap)
        (OMA.S_mo_52065.multiply bSym (F (weylL2 n)))) atTop (𝓝 0) := by
    have hc : Continuous ((ContinuousLinearMap.id ℂ H - OMA.S_mo_52065.multiply bSym) ∘L
        F.symm.toContinuousLinearEquiv.toContinuousLinearMap) :=
      ContinuousLinearMap.continuous _
    have ht := hc.continuousAt.tendsto.comp tendsto_multiply_bSym_fourier_weyl
    simpa [Function.comp_def] using ht
  exact h2.congr fun n => operator_clip_apply_of_mul_zero _ (multiply_bSym_weyl_eq_zero n)

end MO52065Proof

theorem OMA.solution : type_of% @OMA.S_mo_52065.main := by
  exact ⟨MO52065Proof.aSym, MO52065Proof.aFun_hasCompactSupport,
    MO52065Proof.isUnit_operator_aSym, MO52065Proof.not_isFredholm_operator_clip⟩
