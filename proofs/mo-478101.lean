import OMAStatements.S_mo_478101

namespace OMA.X_mo_478101

open MeasureTheory TemperedDistribution Filter Topology Set
open scoped FourierTransform BigOperators InnerProductSpace SchwartzMap

abbrev Domain := OMA.S_mo_478101.Domain
noncomputable abbrev L2 := OMA.S_mo_478101.L2
abbrev Sobolev := OMA.S_mo_478101.Sobolev
abbrev SmoothTest := OMA.S_mo_478101.SmoothTest

/-! ### Part A: 1D smooth even partition of unity -/

noncomputable def bump1 : ContDiffBump (0 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def b1 (t : ℝ) : ℝ := bump1.normed volume t

lemma b1_contDiff : ContDiff ℝ (⊤ : ℕ∞) b1 := bump1.contDiff_normed

lemma b1_hasCompactSupport : HasCompactSupport b1 := bump1.hasCompactSupport_normed

lemma b1_nonneg (t : ℝ) : 0 ≤ b1 t := bump1.nonneg_normed t

lemma b1_neg (t : ℝ) : b1 (-t) = b1 t := bump1.normed_neg t

lemma b1_integral : ∫ t : ℝ, b1 t ∂volume = 1 := bump1.integral_normed

lemma b1_integrable : Integrable b1 volume :=
  b1_contDiff.continuous.integrable_of_hasCompactSupport b1_hasCompactSupport

lemma b1_eq_zero_of_abs_ge {t : ℝ} (ht : 1 / 4 ≤ |t|) : b1 t = 0 := by
  by_contra h
  have hmem : t ∈ Function.support (bump1.normed volume) := h
  rw [bump1.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  have : bump1.rOut = 1 / 4 := rfl
  linarith

noncomputable def boxInd : ℝ → ℝ :=
  Set.indicator (Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ => (1 : ℝ))

lemma boxInd_integrable : Integrable boxInd volume := by
  rw [boxInd, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)

noncomputable def ψ (t : ℝ) : ℝ :=
  convolution boxInd b1 (ContinuousLinearMap.mul ℝ ℝ) volume t

lemma ψ_eq_setIntegral (t : ℝ) :
    ψ t = ∫ u in Icc (-1 / 2 : ℝ) (1 / 2), b1 (t - u) ∂volume := by
  unfold ψ convolution boxInd
  simp only [ContinuousLinearMap.mul_apply']
  rw [← integral_indicator measurableSet_Icc]
  congr 1
  ext u
  simp only [Set.indicator]
  split_ifs <;> ring

lemma ψ_contDiff : ContDiff ℝ (⊤ : ℕ∞) ψ :=
  b1_hasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    boxInd_integrable.locallyIntegrable b1_contDiff

lemma ψ_nonneg (t : ℝ) : 0 ≤ ψ t := by
  rw [ψ_eq_setIntegral]
  exact setIntegral_nonneg measurableSet_Icc fun u _ => b1_nonneg (t - u)

lemma ψ_eq_zero_of_abs_ge {t : ℝ} (ht : 3 / 4 ≤ |t|) : ψ t = 0 := by
  rw [ψ_eq_setIntegral]
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
  apply b1_eq_zero_of_abs_ge
  have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  have htri : |t| ≤ |t - u| + |u| := by
    simpa [sub_add_cancel] using abs_add_le (t - u) u
  linarith

lemma ψ_hasCompactSupport : HasCompactSupport ψ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-3 / 4 : ℝ)) (b := 3 / 4)) ?_
  intro t ht
  by_contra hnot
  have habs : 3 / 4 ≤ |t| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact ht (ψ_eq_zero_of_abs_ge habs)

lemma ψ_neg (t : ℝ) : ψ (-t) = ψ t := by
  rw [ψ_eq_setIntegral, ψ_eq_setIntegral]
  have h1 : ∀ u : ℝ, b1 (-t - u) = b1 (t - (-u)) := fun u => by
    rw [← b1_neg]; congr 1; ring
  simp_rw [h1]
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  rw [← integral_neg_eq_self (fun u => (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun u => b1 (t - u)) u)]
  congr 1
  ext u
  simp only [Set.indicator]
  split_ifs with h1 h2 h2
  · congr 1
  · exfalso; exact h2 ⟨by linarith [h1.2], by linarith [h1.1]⟩
  · exfalso; exact h1 ⟨by linarith [h2.2], by linarith [h2.1]⟩
  · rfl

lemma ψ_integral : ∫ t : ℝ, ψ t ∂volume = 1 := by
  unfold ψ
  rw [integral_convolution (ContinuousLinearMap.mul ℝ ℝ) boxInd_integrable b1_integrable]
  simp only [ContinuousLinearMap.mul_apply', b1_integral, mul_one, boxInd]
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one, Measure.real,
    Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

lemma ψ_integrable : Integrable ψ volume :=
  ψ_contDiff.continuous.integrable_of_hasCompactSupport ψ_hasCompactSupport

lemma ψ_shift_eq_Ioc (t : ℝ) (m : ℤ) :
    ψ (t - m) = ∫ v in Ioc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2), b1 (t - v) ∂volume := by
  rw [ψ_eq_setIntegral, integral_Icc_eq_integral_Ioc]
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  have hsub := integral_sub_right_eq_self (μ := volume)
    (fun v => (Ioc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).indicator (fun v => b1 (t - v)) v) (-(m : ℝ))
  rw [← hsub]
  congr 1
  ext u
  simp only [sub_neg_eq_add, Set.indicator]
  split_ifs with h1 h2 h2
  · congr 1; ring
  · exfalso; exact h2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · exfalso; exact h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · rfl

lemma sum_Ioc_integral (f : ℝ → ℝ) (hf : Integrable f volume) (a : ℤ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      ∫ v in Ioc ((a + j : ℤ) - 1 / 2 : ℝ) ((a + j : ℤ) + 1 / 2 : ℝ), f v ∂volume =
    ∫ v in Ioc ((a : ℝ) - 1 / 2) ((a + k : ℤ) + 1 / 2 : ℝ), f v ∂volume := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hdisj : Disjoint (Ioc ((a : ℝ) - 1 / 2) ((a + k : ℤ) + 1 / 2 : ℝ))
        (Ioc ((a + ((k + 1 : ℕ) : ℤ) : ℤ) - 1 / 2 : ℝ) ((a + ((k + 1 : ℕ) : ℤ) : ℤ) + 1 / 2 : ℝ)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 : x ≤ (a : ℝ) + k + 1 / 2 := by push_cast at hx1; linarith [hx1.2]
      have h2 : (a : ℝ) + k + 1 / 2 < x := by push_cast at hx2; linarith [hx2.1]
      linarith
    rw [← setIntegral_union hdisj measurableSet_Ioc hf.integrableOn hf.integrableOn]
    congr 2
    have heq1 : ((a + ((k + 1 : ℕ) : ℤ) : ℤ) - 1 / 2 : ℝ) = ((a + k : ℤ) + 1 / 2 : ℝ) := by
      push_cast; ring
    rw [heq1]
    have hle1 : (a : ℝ) - 1 / 2 ≤ ((a + k : ℤ) : ℝ) + 1 / 2 := by push_cast; linarith
    have hle2 : ((a + k : ℤ) : ℝ) + 1 / 2 ≤ ((a + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1 / 2 := by
      push_cast; linarith
    exact Ioc_union_Ioc_eq_Ioc hle1 hle2

lemma ψ_sum_eq_one {t : ℝ} {B : ℕ} (ht : |t| ≤ (B : ℝ) + 1 / 4) :
    ∑ m ∈ (Finset.range (2 * (B + 1) + 1)).image (fun j : ℕ => (j : ℤ) - ((B + 1 : ℕ) : ℤ)),
      ψ (t - m) = 1 := by
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ) - ((B + 1 : ℕ) : ℤ)) := fun i j h => by
    have : (i : ℤ) = (j : ℤ) := sub_left_injective h
    exact Int.ofNat.inj this
  rw [Finset.sum_image (fun i _ j _ h => hinj h)]
  have hshift : ∀ j : ℕ, ((j : ℤ) - ((B + 1 : ℕ) : ℤ)) = (-((B + 1 : ℕ) : ℤ)) + j := fun j => by ring
  simp_rw [hshift, ψ_shift_eq_Ioc]
  have hf : Integrable (fun v => b1 (t - v)) volume := b1_integrable.comp_sub_left t
  rw [sum_Ioc_integral (fun v => b1 (t - v)) hf (-((B + 1 : ℕ) : ℤ)) (2 * (B + 1))]
  have hlow : (((-((B + 1 : ℕ) : ℤ) : ℤ) : ℝ) - 1 / 2) = -(B : ℝ) - 3 / 2 := by push_cast; ring
  have hhi : (((-((B + 1 : ℕ) : ℤ) + (2 * (B + 1) : ℕ) : ℤ) : ℝ) + 1 / 2) = (B : ℝ) + 3 / 2 := by
    push_cast; ring
  rw [hlow, hhi]
  have hEq : ∫ v in Ioc (-(B : ℝ) - 3 / 2) ((B : ℝ) + 3 / 2), b1 (t - v) ∂volume =
      ∫ v : ℝ, b1 (t - v) ∂volume := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
    ext v
    by_cases hv : v ∈ Ioc (-(B : ℝ) - 3 / 2) ((B : ℝ) + 3 / 2)
    · simp [hv]
    · simp only [Set.indicator_of_notMem hv]
      symm
      apply b1_eq_zero_of_abs_ge
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hv
      rw [abs_le] at ht
      rcases hv with h1 | h2
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
  rw [hEq, integral_sub_left_eq_self b1 volume t, b1_integral]

/-! ### Part B: n-dimensional kernel and mollifier sequence -/

noncomputable def η (n : ℕ) (y : Domain n) : ℝ := ∏ i : Fin n, ψ (y i)

lemma η_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (η n) := by
  unfold η
  have h : ∀ s : Finset (Fin n), ContDiff ℝ (⊤ : ℕ∞) (fun y : Domain n => ∏ i ∈ s, ψ (y i)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simpa using (contDiff_const (c := (1 : ℝ)))
    | cons a s ha ih =>
      have heq : (fun y : Domain n => ∏ i ∈ Finset.cons a s ha, ψ (y i)) =
          (fun y : Domain n => ψ (EuclideanSpace.proj a y)) * (fun y : Domain n => ∏ i ∈ s, ψ (y i)) := by
        ext y
        exact Finset.prod_cons (a := a) (s := s) (f := fun i => ψ (y i)) ha
      rw [heq]
      have ha_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Domain n => ψ (EuclideanSpace.proj a y)) :=
        ψ_contDiff.comp (EuclideanSpace.proj a : Domain n →L[ℝ] ℝ).contDiff
      exact ha_cd.mul ih
  exact h Finset.univ

lemma η_nonneg (n : ℕ) (y : Domain n) : 0 ≤ η n y :=
  Finset.prod_nonneg fun i _ => ψ_nonneg (y i)

lemma η_neg (n : ℕ) (y : Domain n) : η n (-y) = η n y := by
  unfold η
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa using ψ_neg (y i)

lemma η_eq_zero_of_exists_coord {n : ℕ} {y : Domain n} (i : Fin n) (hi : 3 / 4 ≤ |y i|) :
    η n y = 0 := by
  unfold η
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ψ_eq_zero_of_abs_ge hi)

lemma η_hasCompactSupport (n : ℕ) : HasCompactSupport (η n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Domain n) (n : ℝ)) ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcoord : ∀ i : Fin n, |y i| ≤ 3 / 4 := by
    intro i
    by_contra h
    push Not at h
    exact hy (η_eq_zero_of_exists_coord i (le_of_lt h))
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin n, ‖y i‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
    calc ∑ i : Fin n, ‖y i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          nlinarith [hcoord i, abs_nonneg (y i)]
      _ = (n : ℝ) := by simp
      _ ≤ (n : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · norm_num
          · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            nlinarith
  calc Real.sqrt (∑ i : Fin n, ‖y i‖ ^ 2)
      ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)

lemma η_integrable (n : ℕ) : Integrable (η n) volume :=
  (η_contDiff n).continuous.integrable_of_hasCompactSupport (η_hasCompactSupport n)

lemma η_integral (n : ℕ) : ∫ y : Domain n, η n y ∂volume = 1 := by
  have hmp := PiLp.volume_preserving_ofLp (Fin n)
  have hcomp : ∫ y : Domain n, η n y ∂volume =
      ∫ x : Fin n → ℝ, (∏ i : Fin n, ψ (x i)) ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
    exact hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
      (fun x : Fin n → ℝ => ∏ i : Fin n, ψ (x i))
  rw [hcomp, integral_fintype_prod_eq_prod (fun _ : Fin n => ψ)]
  simp [ψ_integral]

noncomputable def ρFun (n k : ℕ) (y : Domain n) : ℝ :=
  (OMA.S_mo_478101.dyadicDenominator k : ℝ) ^ n *
    η n ((OMA.S_mo_478101.dyadicDenominator k : ℝ) • y)

lemma dyadicDenominator_pos (k : ℕ) : (0 : ℝ) < (OMA.S_mo_478101.dyadicDenominator k : ℝ) := by
  unfold OMA.S_mo_478101.dyadicDenominator
  positivity

lemma ρFun_contDiff (n k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ρFun n k) := by
  unfold ρFun
  have hsmul : ContDiff ℝ (⊤ : ℕ∞) (fun y : Domain n => (OMA.S_mo_478101.dyadicDenominator k : ℝ) • y) :=
    ((OMA.S_mo_478101.dyadicDenominator k : ℝ) • ContinuousLinearMap.id ℝ (Domain n)).contDiff
  exact contDiff_const.mul ((η_contDiff n).comp hsmul)

lemma ρFun_hasCompactSupport (n k : ℕ) : HasCompactSupport (ρFun n k) := by
  unfold ρFun
  have hpos := dyadicDenominator_pos k
  have hsmul : HasCompactSupport (fun y : Domain n => η n ((OMA.S_mo_478101.dyadicDenominator k : ℝ) • y)) :=
    (η_hasCompactSupport n).comp_homeomorph (Homeomorph.smulOfNeZero _ (ne_of_gt hpos))
  exact hsmul.mul_left

lemma ρFun_nonneg (n k : ℕ) (y : Domain n) : 0 ≤ ρFun n k y :=
  mul_nonneg (pow_nonneg (le_of_lt (dyadicDenominator_pos k)) n) (η_nonneg n _)

lemma ρFun_neg (n k : ℕ) (y : Domain n) : ρFun n k (-y) = ρFun n k y := by
  unfold ρFun
  rw [smul_neg, η_neg]

lemma ρFun_integrable (n k : ℕ) : Integrable (ρFun n k) volume :=
  (ρFun_contDiff n k).continuous.integrable_of_hasCompactSupport (ρFun_hasCompactSupport n k)

lemma ρFun_integral_mul (n k : ℕ) (φ : Domain n → ℝ) :
    ∫ x : Domain n, ρFun n k x * φ x ∂volume =
    ∫ u : Domain n, η n u * φ ((OMA.S_mo_478101.dyadicDenominator k : ℝ)⁻¹ • u) ∂volume := by
  set d : ℝ := (OMA.S_mo_478101.dyadicDenominator k : ℝ)
  have hd : 0 < d := dyadicDenominator_pos k
  have hfinrank : Module.finrank ℝ (Domain n) = n := by
    simp [Domain]
  have h1 : ∀ x : Domain n, ρFun n k x * φ x =
      d ^ n * (fun u => η n u * φ (d⁻¹ • u)) (d • x) := by
    intro x
    simp only [ρFun, d, mul_assoc, inv_smul_smul₀ (ne_of_gt hd)]
  simp_rw [h1, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (μ := volume) (fun u => η n u * φ (d⁻¹ • u)) d (hR := le_of_lt hd)]
  rw [hfinrank, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n (ne_of_gt hd)), one_mul]

lemma ρFun_integral (n k : ℕ) : ∫ x : Domain n, ρFun n k x ∂volume = 1 := by
  have h := ρFun_integral_mul n k (fun _ => (1 : ℝ))
  simpa [η_integral n] using h

noncomputable def ρ (n k : ℕ) : SmoothTest n where
  toFun := ρFun n k
  contDiff' := ρFun_contDiff n k
  hasCompactSupport' := ρFun_hasCompactSupport n k
  tsupport_subset' := subset_univ _

lemma ρ_weak_limit (n : ℕ) (φ : SmoothTest n) :
    Tendsto (fun k => ∫ x : Domain n, ρ n k x * φ x ∂volume) atTop (𝓝 (φ 0)) := by
  have hrew : ∀ k, ∫ x : Domain n, ρ n k x * φ x ∂volume =
      ∫ u : Domain n, η n u * φ ((OMA.S_mo_478101.dyadicDenominator k : ℝ)⁻¹ • u) ∂volume :=
    fun k => ρFun_integral_mul n k φ
  simp_rw [hrew]
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (φ 0)) (hC 0)
  have hlim_eq : φ 0 = ∫ u : Domain n, η n u * φ 0 ∂volume := by
    rw [integral_mul_const, η_integral n, one_mul]
  rw [hlim_eq]
  refine tendsto_integral_of_dominated_convergence (fun u => η n u * C) ?_ ?_ ?_ ?_
  · intro k
    have hsmul : Continuous (fun u : Domain n => ((OMA.S_mo_478101.dyadicDenominator k : ℝ)⁻¹ : ℝ) • u) :=
      (((OMA.S_mo_478101.dyadicDenominator k : ℝ)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Domain n)).continuous
    exact ((η_contDiff n).continuous.mul (φ.continuous.comp hsmul)).aestronglyMeasurable
  · exact (η_integrable n).mul_const C
  · intro k
    refine ae_of_all _ fun u => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (η_nonneg n u)]
    exact mul_le_mul_of_nonneg_left (hC _) (η_nonneg n u)
  · refine ae_of_all _ fun u => ?_
    have hinv : Tendsto (fun k : ℕ => (OMA.S_mo_478101.dyadicDenominator k : ℝ)⁻¹) atTop (𝓝 0) := by
      unfold OMA.S_mo_478101.dyadicDenominator
      have hpow : Tendsto (fun k : ℕ => ((2 : ℝ) ^ (k + 1))) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
      have hcast : (fun k : ℕ => ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹) = (fun k : ℕ => ((2 : ℝ) ^ (k + 1))⁻¹) := by
        ext k; push_cast; rfl
      rw [hcast]
      exact tendsto_inv_atTop_zero.comp hpow
    have hsmul : Tendsto (fun k : ℕ => (OMA.S_mo_478101.dyadicDenominator k : ℝ)⁻¹ • u) atTop (𝓝 (0 : Domain n)) := by
      simpa using hinv.smul_const u
    exact tendsto_const_nhds.mul (φ.continuous.continuousAt.tendsto.comp hsmul)

/-! ### Part C: Mollification maps L² into H^s -/

lemma conv_eq_integral_sub (n k : ℕ) (f : Domain n → ℝ) (x : Domain n) :
    convolution (ρFun n k) f (ContinuousLinearMap.mul ℝ ℝ) volume x =
    ∫ y : Domain n, ρFun n k (x - y) * f y ∂volume := by
  unfold convolution
  simp only [ContinuousLinearMap.mul_apply']
  rw [← integral_sub_left_eq_self (fun y => ρFun n k (x - y) * f y) volume x]
  simp

lemma convolution_memLp_two (n k : ℕ) (f : L2 n) :
    MemLp (convolution (ρFun n k) (f : Domain n → ℝ) (ContinuousLinearMap.mul ℝ ℝ) volume) 2 volume := by
  have hf_lp : MemLp (f : Domain n → ℝ) 2 volume := Lp.memLp f
  have hf_loc : LocallyIntegrable (f : Domain n → ℝ) volume := hf_lp.locallyIntegrable (by norm_num)
  have hcont : Continuous (convolution (ρFun n k) (f : Domain n → ℝ) (ContinuousLinearMap.mul ℝ ℝ) volume) :=
    ((ρFun_hasCompactSupport n k).contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      (ρFun_contDiff n k) hf_loc).continuous
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  have hpt : ∀ x : Domain n,
      ‖convolution (ρFun n k) (f : Domain n → ℝ) (ContinuousLinearMap.mul ℝ ℝ) volume x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ y : Domain n, ENNReal.ofReal (ρFun n k (x - y)) * ‖(f : Domain n → ℝ) y‖ₑ ^ (2 : ℝ) ∂volume := by
    intro x
    have hcs_real :
        |convolution (ρFun n k) (f : Domain n → ℝ) (ContinuousLinearMap.mul ℝ ℝ) volume x| ≤
        ∫ y : Domain n, ρFun n k (x - y) * |(f : Domain n → ℝ) y| ∂volume := by
      rw [conv_eq_integral_sub]
      calc |∫ y, ρFun n k (x - y) * (f : Domain n → ℝ) y ∂volume|
          ≤ ∫ y, |ρFun n k (x - y) * (f : Domain n → ℝ) y| ∂volume := abs_integral_le_integral_abs
        _ = ∫ y, ρFun n k (x - y) * |(f : Domain n → ℝ) y| ∂volume := by
            congr 1; ext y; rw [abs_mul, abs_of_nonneg (ρFun_nonneg n k _)]
    have h1_enorm :
        ‖convolution (ρFun n k) (f : Domain n → ℝ) (ContinuousLinearMap.mul ℝ ℝ) volume x‖ₑ ≤
        ∫⁻ y : Domain n, ENNReal.ofReal (ρFun n k (x - y)) * ‖(f : Domain n → ℝ) y‖ₑ ∂volume := by
      have hle := ENNReal.ofReal_le_ofReal hcs_real
      rw [← Real.enorm_eq_ofReal_abs] at hle
      refine le_trans hle ?_
      rw [ofReal_integral_eq_lintegral_ofReal]
      · refine le_of_eq (lintegral_congr fun y => ?_)
        rw [ENNReal.ofReal_mul (ρFun_nonneg n k _), Real.enorm_eq_ofReal_abs]
      · have hrho_l2 : MemLp (fun y => ρFun n k (x - y)) 2 volume := by
          have hc : Continuous (fun y => ρFun n k (x - y)) :=
            (ρFun_contDiff n k).continuous.comp (continuous_const.sub continuous_id)
          have hsupp : HasCompactSupport (fun y => ρFun n k (x - y)) :=
            (ρFun_hasCompactSupport n k).comp_homeomorph (Homeomorph.subLeft x)
          exact hc.memLp_of_hasCompactSupport hsupp
        exact (hrho_l2.integrable_mul hf_lp.abs)
      · exact ae_of_all _ fun y => mul_nonneg (ρFun_nonneg n k _) (abs_nonneg _)
    -- Cauchy-Schwarz in ENNReal via Holder (p = 2, q = 2)
    have hholder :
        ∫⁻ y : Domain n, ENNReal.ofReal (ρFun n k (x - y)) * ‖(f : Domain n → ℝ) y‖ₑ ∂volume ≤
        (∫⁻ y : Domain n, (ENNReal.ofReal (ρFun n k (x - y)) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) *
        (∫⁻ y : Domain n, (ENNReal.ofReal (ρFun n k (x - y)) ^ ((1 : ℝ) / 2) * ‖(f : Domain n → ℝ) y‖ₑ) ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) := by
      have hfactor : ∀ y : Domain n,
          ENNReal.ofReal (ρFun n k (x - y)) * ‖(f : Domain n → ℝ) y‖ₑ =
          (ENNReal.ofReal (ρFun n k (x - y)) ^ ((1 : ℝ) / 2)) *
          (ENNReal.ofReal (ρFun n k (x - y)) ^ ((1 : ℝ) / 2) * ‖(f : Domain n → ℝ) y‖ₑ) := by
        intro y
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
      simp_rw [hfactor]
      have hm1 : AEMeasurable (fun y : Domain n => ENNReal.ofReal (ρFun n k (x - y)) ^ ((1 : ℝ) / 2)) volume :=
        (((ρFun_contDiff n k).continuous.comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal.pow_const _).aemeasurable
      have hm2 : AEMeasurable (fun y : Domain n => ENNReal.ofReal (ρFun n k (x - y)) ^ ((1 : ℝ) / 2) * ‖(f : Domain n → ℝ) y‖ₑ) volume :=
        hm1.mul hf_lp.aestronglyMeasurable.enorm
      have hpq : Real.HolderConjugate 2 2 := by
        constructor <;> norm_num
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hm1 hm2
    have hsimp1 :
        ∫⁻ y : Domain n, (ENNReal.ofReal (ρFun n k (x - y)) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) ∂volume = 1 := by
      have hsq : ∀ y : Domain n, (ENNReal.ofReal (ρFun n k (x - y)) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) =
          ENNReal.ofReal (ρFun n k (x - y)) := by
        intro y
        rw [← ENNReal.rpow_mul]; norm_num
      simp_rw [hsq]
      rw [← ofReal_integral_eq_lintegral_ofReal ((ρFun_integrable n k).comp_sub_left x)
        (ae_of_all _ fun y => ρFun_nonneg n k _)]
      rw [integral_sub_left_eq_self (ρFun n k) volume x, ρFun_integral n k, ENNReal.ofReal_one]
    have hsimp2 :
        ∫⁻ y : Domain n, (ENNReal.ofReal (ρFun n k (x - y)) ^ ((1 : ℝ) / 2) * ‖(f : Domain n → ℝ) y‖ₑ) ^ (2 : ℝ) ∂volume =
        ∫⁻ y : Domain n, ENNReal.ofReal (ρFun n k (x - y)) * ‖(f : Domain n → ℝ) y‖ₑ ^ (2 : ℝ) ∂volume := by
      refine lintegral_congr fun y => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num
    rw [hsimp1, ENNReal.one_rpow, one_mul, hsimp2] at hholder
    calc ‖convolution (ρFun n k) (f : Domain n → ℝ) (ContinuousLinearMap.mul ℝ ℝ) volume x‖ₑ ^ (2 : ℝ)
        ≤ ((∫⁻ y : Domain n, ENNReal.ofReal (ρFun n k (x - y)) * ‖(f : Domain n → ℝ) y‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (le_trans h1_enorm hholder) (by norm_num)
      _ = ∫⁻ y : Domain n, ENNReal.ofReal (ρFun n k (x - y)) * ‖(f : Domain n → ℝ) y‖ₑ ^ (2 : ℝ) ∂volume := by
          rw [← ENNReal.rpow_mul]; norm_num
  have hton :
      ∫⁻ x : Domain n, ∫⁻ y : Domain n, ENNReal.ofReal (ρFun n k (x - y)) * ‖(f : Domain n → ℝ) y‖ₑ ^ (2 : ℝ) ∂volume ∂volume =
      ∫⁻ y : Domain n, ‖(f : Domain n → ℝ) y‖ₑ ^ (2 : ℝ) ∂volume := by
    have hmeas : AEMeasurable (fun p : Domain n × Domain n =>
        ENNReal.ofReal (ρFun n k (p.1 - p.2)) * ‖(f : Domain n → ℝ) p.2‖ₑ ^ (2 : ℝ))
        (volume.prod volume) := by
      have hm1 : AEMeasurable (fun p : Domain n × Domain n => ENNReal.ofReal (ρFun n k (p.1 - p.2))) (volume.prod volume) :=
        (((ρFun_contDiff n k).continuous.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).aemeasurable
      have hm2 : AEMeasurable (fun p : Domain n × Domain n => ‖(f : Domain n → ℝ) p.2‖ₑ ^ (2 : ℝ)) (volume.prod volume) :=
        (hf_lp.aestronglyMeasurable.enorm.pow_const (2 : ℝ)).comp_snd
      exact hm1.mul hm2
    rw [lintegral_lintegral_swap hmeas]
    refine lintegral_congr fun y => ?_
    have hmy : AEMeasurable (fun x : Domain n => ENNReal.ofReal (ρFun n k (x - y))) volume :=
      (((ρFun_contDiff n k).continuous.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal).aemeasurable
    rw [lintegral_mul_const'' _ hmy]
    have hrho_int : ∫⁻ x : Domain n, ENNReal.ofReal (ρFun n k (x - y)) ∂volume = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((ρFun_integrable n k).comp_sub_right y)
        (ae_of_all _ fun x => ρFun_nonneg n k _)]
      rw [integral_sub_right_eq_self (μ := volume) (ρFun n k) y, ρFun_integral n k, ENNReal.ofReal_one]
    rw [hrho_int, one_mul]
  calc ∫⁻ x : Domain n, ‖convolution (ρFun n k) (f : Domain n → ℝ) (ContinuousLinearMap.mul ℝ ℝ) volume x‖ₑ ^ (2 : ℝ) ∂volume
      ≤ ∫⁻ x : Domain n, ∫⁻ y : Domain n, ENNReal.ofReal (ρFun n k (x - y)) * ‖(f : Domain n → ℝ) y‖ₑ ^ (2 : ℝ) ∂volume ∂volume :=
        lintegral_mono hpt
    _ = ∫⁻ y : Domain n, ‖(f : Domain n → ℝ) y‖ₑ ^ (2 : ℝ) ∂volume := hton
    _ < ⊤ := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).mp hf_lp.2

noncomputable def ρSchwartz (n k : ℕ) : 𝓢(Domain n, ℂ) :=
  ((ρFun_hasCompactSupport n k).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (ρFun_contDiff n k))

lemma ρSchwartz_apply (n k : ℕ) (x : Domain n) :
    ρSchwartz n k x = Complex.ofReal (ρFun n k x) := rfl

lemma fourier_conv_eq_smulLeft (n k : ℕ) (f : L2 n)
    (gC : Lp ℂ 2 (volume : Measure (Domain n)))
    (hgC : (fun x => Complex.ofReal (convolution (ρFun n k) (f : Domain n → ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) volume x)) =ᵐ[volume] gC) :
    let hfC : MemLp (fun x => Complex.ofReal ((f : Domain n → ℝ) x)) 2 volume := (Lp.memLp f).ofReal
    let fC : Lp ℂ 2 (volume : Measure (Domain n)) := hfC.toLp _
    𝓕 (Lp.toTemperedDistribution gC) =
      TemperedDistribution.smulLeftCLM ℂ (fun ξ => 𝓕 (ρSchwartz n k) ξ)
        (𝓕 (Lp.toTemperedDistribution fC)) := by
  intro hfC fC
  ext φ
  rw [TemperedDistribution.fourier_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  -- Rewrite gC and fC using their a.e. equalities
  have h1 : ∫ x : Domain n, (𝓕 φ) x • (gC : Domain n → ℂ) x ∂volume =
      ∫ x : Domain n, (𝓕 φ) x * Complex.ofReal (convolution (ρFun n k) (f : Domain n → ℝ)
        (ContinuousLinearMap.mul ℝ ℝ) volume x) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hgC] with x hx
    rw [smul_eq_mul, hx]
  have h2 : ∫ y : Domain n, (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun ξ => 𝓕 (ρSchwartz n k) ξ) φ)) y •
        (fC : Domain n → ℂ) y ∂volume =
      ∫ y : Domain n, (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun ξ => 𝓕 (ρSchwartz n k) ξ) φ)) y *
        Complex.ofReal ((f : Domain n → ℝ) y) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hfC.coeFn_toLp] with y hy
    rw [smul_eq_mul, hy]
  rw [h1, h2]
  -- Identify 𝓕 (smulLeftCLM (𝓕 ρS) φ) y = ∫ x, ρS (x - y) * (𝓕 φ) x
  have hkern : ∀ y : Domain n,
      (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun ξ => 𝓕 (ρSchwartz n k) ξ) φ)) y =
      ∫ x : Domain n, (ρSchwartz n k) (x - y) * (𝓕 φ) x ∂volume := by
    intro y
    have hsmul_eq : SchwartzMap.smulLeftCLM ℂ (fun ξ => 𝓕 (ρSchwartz n k) ξ) φ =
        SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 (ρSchwartz n k)) φ := by
      ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply (𝓕 (ρSchwartz n k)).hasTemperateGrowth,
        SchwartzMap.pairing_apply]
      simp [smul_eq_mul]
    rw [hsmul_eq]
    have hconv_id : SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 (ρSchwartz n k)) φ =
        𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (ρSchwartz n k) (𝓕⁻ φ)) := by
      rw [SchwartzMap.fourier_convolution]
      simp
    rw [hconv_id]
    have hff : (𝓕 (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (ρSchwartz n k) (𝓕⁻ φ)))) y =
        (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (ρSchwartz n k) (𝓕⁻ φ)) (-y) := by
      set h : 𝓢(Domain n, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (ρSchwartz n k) (𝓕⁻ φ)
      have h1 : (𝓕⁻ (𝓕 h)) (-y) = (𝓕 (𝓕 h)) y := by
        have hstep := Real.fourierInv_eq_fourier_neg (⇑(𝓕 h : 𝓢(Domain n, ℂ))) (-y)
        rw [neg_neg] at hstep
        simpa only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] using hstep
      rw [← h1]
      simp
    rw [hff, SchwartzMap.convolution_apply]
    unfold convolution
    simp only [ContinuousLinearMap.mul_apply']
    have hsh := (integral_sub_right_eq_self (μ := volume)
      (fun t : Domain n => ρSchwartz n k t * (𝓕⁻ φ) (-y - t)) y).symm
    rw [hsh]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    have harg : -y - (u - y) = -u := by abel
    rw [harg, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe]
    simpa using congrArg (ρSchwartz n k (u - y) * ·) (Real.fourierInv_eq_fourier_neg (⇑φ) (-u))
  simp_rw [hkern]
  -- Fubini's theorem on Domain n × Domain n
  have hconv_ofReal : ∀ x : Domain n,
      Complex.ofReal (convolution (ρFun n k) (f : Domain n → ℝ) (ContinuousLinearMap.mul ℝ ℝ) volume x) =
      ∫ y : Domain n, ρSchwartz n k (x - y) * Complex.ofReal ((f : Domain n → ℝ) y) ∂volume := by
    intro x
    rw [conv_eq_integral_sub]
    simp only [ρSchwartz_apply]
    change Complex.ofRealCLM (∫ y : Domain n, ρFun n k (x - y) * (f : Domain n → ℝ) y ∂volume) = _
    rw [← Complex.ofRealCLM.integral_comp_comm]
    · congr 1; ext y; simp
    · have hrho_l2 : MemLp (fun y => ρFun n k (x - y)) 2 volume := by
        have hc : Continuous (fun y => ρFun n k (x - y)) :=
          (ρFun_contDiff n k).continuous.comp (continuous_const.sub continuous_id)
        have hsupp : HasCompactSupport (fun y => ρFun n k (x - y)) :=
          (ρFun_hasCompactSupport n k).comp_homeomorph (Homeomorph.subLeft x)
        exact hc.memLp_of_hasCompactSupport hsupp
      exact hrho_l2.integrable_mul (Lp.memLp f)
  simp_rw [hconv_ofReal]
  have hfub : Integrable (fun p : Domain n × Domain n =>
      (𝓕 φ) p.1 * (ρSchwartz n k (p.1 - p.2) * Complex.ofReal ((f : Domain n → ℝ) p.2)))
      (volume.prod volume) := by
    have haesm : AEStronglyMeasurable (fun p : Domain n × Domain n =>
        (𝓕 φ) p.1 * (ρSchwartz n k (p.1 - p.2) * Complex.ofReal ((f : Domain n → ℝ) p.2)))
        (volume.prod volume) := by
      have hm1 : AEStronglyMeasurable (fun p : Domain n × Domain n => (𝓕 φ) p.1) (volume.prod volume) :=
        ((𝓕 φ).continuous.comp continuous_fst).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun p : Domain n × Domain n => ρSchwartz n k (p.1 - p.2)) (volume.prod volume) :=
        ((ρSchwartz n k).continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      have hm3 : AEStronglyMeasurable (fun p : Domain n × Domain n => Complex.ofReal ((f : Domain n → ℝ) p.2)) (volume.prod volume) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.memLp f).aestronglyMeasurable).comp_snd
      exact hm1.mul (hm2.mul hm3)
    refine ⟨haesm, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hle : ∀ p : Domain n × Domain n,
        ‖(𝓕 φ) p.1 * (ρSchwartz n k (p.1 - p.2) * Complex.ofReal ((f : Domain n → ℝ) p.2))‖ₑ ≤
        ENNReal.ofReal (ρFun n k (p.1 - p.2)) * (‖(𝓕 φ) p.1‖ₑ ^ (2 : ℝ) + ‖(f : Domain n → ℝ) p.2‖ₑ ^ (2 : ℝ)) := by
      intro p
      rw [enorm_mul, enorm_mul]
      have hrho_e : ‖ρSchwartz n k (p.1 - p.2)‖ₑ = ENNReal.ofReal (ρFun n k (p.1 - p.2)) := by
        rw [ρSchwartz_apply, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ρFun_nonneg n k _)]
      have hf_e : ‖Complex.ofReal ((f : Domain n → ℝ) p.2)‖ₑ = ‖(f : Domain n → ℝ) p.2‖ₑ := by
        rw [← ofReal_norm, Complex.norm_real, ofReal_norm]
      rw [hrho_e, hf_e]
      calc ‖(𝓕 φ) p.1‖ₑ * (ENNReal.ofReal (ρFun n k (p.1 - p.2)) * ‖(f : Domain n → ℝ) p.2‖ₑ)
          = ENNReal.ofReal (ρFun n k (p.1 - p.2)) * (‖(𝓕 φ) p.1‖ₑ * ‖(f : Domain n → ℝ) p.2‖ₑ) := by ring
        _ ≤ ENNReal.ofReal (ρFun n k (p.1 - p.2)) * (‖(𝓕 φ) p.1‖ₑ ^ (2 : ℝ) + ‖(f : Domain n → ℝ) p.2‖ₑ ^ (2 : ℝ)) := by
            gcongr
            rcases le_total ‖(𝓕 φ) p.1‖ₑ ‖(f : Domain n → ℝ) p.2‖ₑ with h | h
            · calc ‖(𝓕 φ) p.1‖ₑ * ‖(f : Domain n → ℝ) p.2‖ₑ
                  ≤ ‖(f : Domain n → ℝ) p.2‖ₑ * ‖(f : Domain n → ℝ) p.2‖ₑ := by gcongr
                _ = ‖(f : Domain n → ℝ) p.2‖ₑ ^ (2 : ℝ) := by rw [ENNReal.rpow_two, sq]
                _ ≤ ‖(𝓕 φ) p.1‖ₑ ^ (2 : ℝ) + ‖(f : Domain n → ℝ) p.2‖ₑ ^ (2 : ℝ) := le_add_self
            · calc ‖(𝓕 φ) p.1‖ₑ * ‖(f : Domain n → ℝ) p.2‖ₑ
                  ≤ ‖(𝓕 φ) p.1‖ₑ * ‖(𝓕 φ) p.1‖ₑ := by gcongr
                _ = ‖(𝓕 φ) p.1‖ₑ ^ (2 : ℝ) := by rw [ENNReal.rpow_two, sq]
                _ ≤ ‖(𝓕 φ) p.1‖ₑ ^ (2 : ℝ) + ‖(f : Domain n → ℝ) p.2‖ₑ ^ (2 : ℝ) := le_self_add
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    have hprod_meas1 : AEMeasurable (fun p : Domain n × Domain n =>
        ENNReal.ofReal (ρFun n k (p.1 - p.2)) * ‖(𝓕 φ) p.1‖ₑ ^ (2 : ℝ)) (volume.prod volume) :=
      ((((ρFun_contDiff n k).continuous.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).aemeasurable).mul
        (((𝓕 φ).continuous.measurable.enorm.pow_const _).comp measurable_fst).aemeasurable
    have hprod_meas2 : AEMeasurable (fun p : Domain n × Domain n =>
        ENNReal.ofReal (ρFun n k (p.1 - p.2)) * ‖(f : Domain n → ℝ) p.2‖ₑ ^ (2 : ℝ)) (volume.prod volume) :=
      ((((ρFun_contDiff n k).continuous.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).aemeasurable).mul
        ((Lp.memLp f).aestronglyMeasurable.enorm.pow_const _).comp_snd
    simp_rw [mul_add]
    rw [lintegral_add_left' hprod_meas1]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · rw [lintegral_prod _ hprod_meas1]
      have hinner : ∀ x : Domain n,
          ∫⁻ y : Domain n, ENNReal.ofReal (ρFun n k (x - y)) * ‖(𝓕 φ) x‖ₑ ^ (2 : ℝ) ∂volume =
          ‖(𝓕 φ) x‖ₑ ^ (2 : ℝ) := by
        intro x
        have hmx : AEMeasurable (fun y : Domain n => ENNReal.ofReal (ρFun n k (x - y))) volume :=
          (((ρFun_contDiff n k).continuous.comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal).aemeasurable
        rw [lintegral_mul_const'' _ hmx]
        have : ∫⁻ y : Domain n, ENNReal.ofReal (ρFun n k (x - y)) ∂volume = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal ((ρFun_integrable n k).comp_sub_left x)
            (ae_of_all _ fun y => ρFun_nonneg n k _)]
          rw [integral_sub_left_eq_self (ρFun n k) volume x, ρFun_integral n k, ENNReal.ofReal_one]
        rw [this, one_mul]
      simp_rw [hinner]
      exact (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).mp ((𝓕 φ).memLp 2 volume).2
    · rw [lintegral_prod_symm _ hprod_meas2]
      have hinner : ∀ y : Domain n,
          ∫⁻ x : Domain n, ENNReal.ofReal (ρFun n k (x - y)) * ‖(f : Domain n → ℝ) y‖ₑ ^ (2 : ℝ) ∂volume =
          ‖(f : Domain n → ℝ) y‖ₑ ^ (2 : ℝ) := by
        intro y
        have hmy : AEMeasurable (fun x : Domain n => ENNReal.ofReal (ρFun n k (x - y))) volume :=
          (((ρFun_contDiff n k).continuous.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal).aemeasurable
        rw [lintegral_mul_const'' _ hmy]
        have : ∫⁻ x : Domain n, ENNReal.ofReal (ρFun n k (x - y)) ∂volume = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal ((ρFun_integrable n k).comp_sub_right y)
            (ae_of_all _ fun x => ρFun_nonneg n k _)]
          rw [integral_sub_right_eq_self (μ := volume) (ρFun n k) y, ρFun_integral n k, ENNReal.ofReal_one]
        rw [this, one_mul]
      simp_rw [hinner]
      exact (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).mp (Lp.memLp f).2
  calc ∫ x : Domain n, (𝓕 φ) x * ∫ y : Domain n, ρSchwartz n k (x - y) * Complex.ofReal ((f : Domain n → ℝ) y) ∂volume ∂volume
      = ∫ x : Domain n, ∫ y : Domain n, (𝓕 φ) x * (ρSchwartz n k (x - y) * Complex.ofReal ((f : Domain n → ℝ) y)) ∂volume ∂volume := by
        congr 1; ext x; rw [integral_const_mul]
    _ = ∫ y : Domain n, ∫ x : Domain n, (𝓕 φ) x * (ρSchwartz n k (x - y) * Complex.ofReal ((f : Domain n → ℝ) y)) ∂volume ∂volume :=
        integral_integral_swap hfub
    _ = ∫ y : Domain n, (∫ x : Domain n, ρSchwartz n k (x - y) * (𝓕 φ) x ∂volume) * Complex.ofReal ((f : Domain n → ℝ) y) ∂volume := by
        congr 1; ext y
        rw [← integral_mul_const]
        congr 1; ext x; ring

lemma convolution_memSobolev (n k : ℕ) (s : ℝ) (f : L2 n) :
    ∃ g : Lp ℂ 2 (volume : Measure (Domain n)),
      ((fun x => Complex.ofReal (convolution (ρFun n k) (f : Domain n → ℝ)
        (ContinuousLinearMap.mul ℝ ℝ) volume x)) =ᵐ[volume] g) ∧
      TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution g) := by
  have hmem : MemLp (fun x => Complex.ofReal (convolution (ρFun n k) (f : Domain n → ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) volume x)) 2 volume := (convolution_memLp_two n k f).ofReal
  set g : Lp ℂ 2 (volume : Measure (Domain n)) := hmem.toLp _
  refine ⟨g, hmem.coeFn_toLp.symm, ?_⟩
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  rw [fourier_conv_eq_smulLeft n k f g hmem.coeFn_toLp.symm]
  have hfC : MemLp (fun x => Complex.ofReal ((f : Domain n → ℝ) x)) 2 volume := (Lp.memLp f).ofReal
  set fC : Lp ℂ 2 (volume : Measure (Domain n)) := hfC.toLp _
  rw [Lp.fourier_toTemperedDistribution_eq fC]
  set mS : 𝓢(Domain n, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun x : Domain n => ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ)) (𝓕 (ρSchwartz n k))
  have hmS_tg : (mS : Domain n → ℂ).HasTemperateGrowth := mS.hasTemperateGrowth
  have hC : ∀ x : Domain n, ‖mS x‖ ≤ (SchwartzMap.seminorm ℝ 0 0) mS :=
    fun x => SchwartzMap.norm_le_seminorm ℝ mS x
  set mB : BoundedContinuousFunction (Domain n) ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup mS mS.continuous ((SchwartzMap.seminorm ℝ 0 0) mS) hC
  have hmB_tg : (mB : Domain n → ℂ).HasTemperateGrowth := hmS_tg
  refine ⟨(mB.memLp_top.toLp _ (μ := volume)) • 𝓕 fC, ?_⟩
  rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq hmB_tg]
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (𝓕 (ρSchwartz n k)).hasTemperateGrowth (by fun_prop)]
  congr 2
  ext x
  change (𝓕 (ρSchwartz n k)) x * Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)) = mS x
  simp only [mS]
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp [mul_comm, Complex.real_smul]

noncomputable def J (n : ℕ) (s : ℝ) (k : ℕ) (f : L2 n) : Sobolev n s :=
  ⟨⟨convolution (ρFun n k) (f : Domain n → ℝ) (ContinuousLinearMap.mul ℝ ℝ) volume,
    ((ρFun_hasCompactSupport n k).contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      (ρFun_contDiff n k) ((Lp.memLp f).locallyIntegrable (by norm_num))).continuous⟩,
    convolution_memSobolev n k s f⟩

/-! ### Part D: Preimage closed submodules and strong convergence of projections -/

noncomputable def transRho (n k : ℕ) (x : Domain n) : L2 n :=
  (((ρFun_contDiff n k).continuous.comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
    ((ρFun_hasCompactSupport n k).comp_homeomorph (Homeomorph.subLeft x))).toLp _

lemma inner_transRho_eq_conv (n k : ℕ) (x : Domain n) (f : L2 n) :
    ⟪transRho n k x, f⟫_ℝ =
      convolution (ρFun n k) (f : Domain n → ℝ) (ContinuousLinearMap.mul ℝ ℝ) volume x := by
  rw [L2.inner_def, conv_eq_integral_sub]
  simp only [RCLike.inner_apply, conj_trivial]
  refine integral_congr_ae ?_
  have hmem : MemLp (fun y : Domain n => ρFun n k (x - y)) 2 volume :=
    ((ρFun_contDiff n k).continuous.comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
      ((ρFun_hasCompactSupport n k).comp_homeomorph (Homeomorph.subLeft x))
  filter_upwards [hmem.coeFn_toLp] with y hy
  change (f : Domain n → ℝ) y * (hmem.toLp _ : Domain n → ℝ) y = ρFun n k (x - y) * (f : Domain n → ℝ) y
  rw [hy, mul_comm]

noncomputable def spanLat (n k : ℕ) : Submodule ℝ (L2 n) :=
  Submodule.span ℝ (transRho n k '' OMA.S_mo_478101.lattice n k)

noncomputable def V (n k : ℕ) : ClosedSubmodule ℝ (L2 n) where
  toSubmodule := (spanLat n k)ᗮ
  isClosed' := Submodule.isClosed_orthogonal (spanLat n k)

lemma mem_V_iff (n : ℕ) (s : ℝ) (k : ℕ) (f : L2 n) :
    f ∈ V n k ↔ J n s k f ∈ OMA.S_mo_478101.latticeVanishing n s k := by
  change f ∈ (spanLat n k)ᗮ ↔ ∀ x ∈ OMA.S_mo_478101.lattice n k, (J n s k f).val x = 0
  rw [spanLat, Submodule.mem_orthogonal]
  constructor
  · intro h x hx
    have h0 := h (transRho n k x) (Submodule.subset_span ⟨x, hx, rfl⟩)
    simpa [J, inner_transRho_eq_conv] using h0
  · intro h g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨x, hx, rfl⟩
      rw [inner_transRho_eq_conv]
      exact h x hx
    · simp
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha
      rw [inner_smul_left, ha, mul_zero]

lemma norm_starProjection_V_le_dist (n k : ℕ) (f g : L2 n) (hg : g ∈ spanLat n k) :
    ‖(V n k).toSubmodule.starProjection f‖ ≤ ‖f - g‖ := by
  have hzero : (V n k).toSubmodule.starProjection g = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    intro v hv
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hv g hg
  have hsub : (V n k).toSubmodule.starProjection f = (V n k).toSubmodule.starProjection (f - g) := by
    rw [map_sub, hzero, sub_zero]
  rw [hsub]
  exact Submodule.norm_starProjection_apply_le _ _

noncomputable def latPt (n k : ℕ) (z : Fin n → ℤ) : Domain n :=
  WithLp.toLp 2 (fun i : Fin n => (z i : ℝ) / (OMA.S_mo_478101.dyadicDenominator k : ℝ))

lemma latPt_mem_lattice (n k : ℕ) (z : Fin n → ℤ)
    (hz : ∀ i, z i ∈ OMA.S_mo_478101.dyadicIndices k) :
    latPt n k z ∈ OMA.S_mo_478101.lattice n k := by
  intro i
  exact ⟨z i, hz i, rfl⟩

lemma eta_sum_eq_one {n k : ℕ} {y : Domain n} (hy : ∀ i : Fin n, |y i| ≤ (k : ℝ)) :
    ∑ z ∈ Fintype.piFinset (fun _ : Fin n => OMA.S_mo_478101.dyadicIndices k),
      η n ((OMA.S_mo_478101.dyadicDenominator k : ℝ) • (latPt n k z - y)) = 1 := by
  set d : ℕ := OMA.S_mo_478101.dyadicDenominator k
  have hd_pos : (0 : ℝ) < (d : ℝ) := dyadicDenominator_pos k
  have hterm : ∀ z : Fin n → ℤ,
      η n ((d : ℝ) • (latPt n k z - y)) = ∏ i : Fin n, ψ ((d : ℝ) * y i - (z i : ℝ)) := by
    intro z
    rw [← η_neg]
    unfold η
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    simp only [PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, latPt, smul_eq_mul]
    have hd_ne : (OMA.S_mo_478101.dyadicDenominator k : ℝ) ≠ 0 := ne_of_gt hd_pos
    dsimp only [d]
    field_simp [hd_ne]
    ring
  simp_rw [hterm]
  rw [← Finset.prod_univ_sum (t := fun _ : Fin n => OMA.S_mo_478101.dyadicIndices k)
    (f := fun i m => ψ ((d : ℝ) * y i - (m : ℝ)))]
  refine Finset.prod_eq_one fun i _ => ?_
  have hd_ge1 : 1 ≤ d := by
    unfold d OMA.S_mo_478101.dyadicDenominator
    exact Nat.one_le_pow (k + 1) 2 (by norm_num)
  have hkd : 1 ≤ (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hd_ge1
  have hB : |(d : ℝ) * y i| ≤ (((k + 1) * d - 1 : ℕ) : ℝ) + 1 / 4 := by
    rw [abs_mul, abs_of_pos hd_pos]
    rw [Nat.cast_sub hkd]
    push_cast
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
    nlinarith [hy i]
  have hbound_eq : ((k + 1) * d - 1) + 1 = (k + 1) * d := Nat.sub_add_cancel hkd
  have hsum := ψ_sum_eq_one (t := (d : ℝ) * y i) (B := (k + 1) * d - 1) hB
  simpa only [OMA.S_mo_478101.dyadicIndices, hbound_eq] using hsum

lemma strong_convergence_on_compact_continuous (n : ℕ) (u : Domain n → ℝ)
    (hu_cont : Continuous u) (hu_supp : HasCompactSupport u) :
    Tendsto (fun k => (V n k).toSubmodule.starProjection
      ((hu_cont.memLp_of_hasCompactSupport hu_supp).toLp _)) atTop (𝓝 0) := by
  have hu_mem : MemLp u 2 volume := hu_cont.memLp_of_hasCompactSupport hu_supp
  set uLp : L2 n := hu_mem.toLp u
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := hu_supp.isCompact.isBounded.subset_closedBall (0 : Domain n)
  set M : ℕ := ⌈max R 0⌉₊ + 2
  have hM_supp : ∀ x : Domain n, (∃ i : Fin n, (M - 1 : ℝ) ≤ |x i|) → u x = 0 := by
    intro x ⟨i, hi⟩
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : Domain n) R := hR (subset_tsupport u hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hxi : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hRM : R ≤ (M : ℝ) - 2 := by
      have h1 : max R 0 ≤ (⌈max R 0⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : R ≤ max R 0 := le_max_left _ _
      simp only [M, Nat.cast_add, Nat.cast_ofNat]
      linarith
    linarith
  let box : Set (Domain n) := {y : Domain n | ∀ i : Fin n, |y i| ≤ (M : ℝ)}
  have hbox_meas : MeasurableSet box := by
    have heq : box = ⋂ i : Fin n, {y : Domain n | |y i| ≤ (M : ℝ)} := by ext y; simp [box]
    rw [heq]
    refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
    exact continuous_abs.measurable.comp (EuclideanSpace.proj i).continuous.measurable
  have hbox_fin : volume box < ⊤ := by
    have hsub : box ⊆ Metric.closedBall (0 : Domain n) ((n : ℝ) * (M : ℝ)) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin n, ‖y i‖ ^ 2 ≤ ((n : ℝ) * (M : ℝ)) ^ 2 := by
        calc ∑ i : Fin n, ‖y i‖ ^ 2
            ≤ ∑ _i : Fin n, (M : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [Real.norm_eq_abs]
              nlinarith [hy i, abs_nonneg (y i)]
          _ = (n : ℝ) * (M : ℝ) ^ 2 := by simp
          _ ≤ ((n : ℝ) * (M : ℝ)) ^ 2 := by
              rcases Nat.eq_zero_or_pos n with rfl | hn
              · norm_num
              · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
                nlinarith [sq_nonneg (M : ℝ)]
      calc Real.sqrt (∑ i : Fin n, ‖y i‖ ^ 2)
          ≤ Real.sqrt (((n : ℝ) * (M : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (n : ℝ) * (M : ℝ) := Real.sqrt_sq (by positivity)
    exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
  set volBox : ℝ := (volume box).toReal
  have hvolBox_nonneg : 0 ≤ volBox := ENNReal.toReal_nonneg
  set δ : ℝ := ε / (2 * (Real.sqrt volBox + 1))
  have hδ_pos : 0 < δ := by positivity
  have huc : UniformContinuous u := hu_supp.uniformContinuous_of_continuous hu_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨γ, hγ_pos, hγ⟩ := huc δ hδ_pos
  -- Choose K large enough so K ≥ M + 2 and (n + 1) / 2^(K + 1) < γ
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, ((n : ℝ) + 1) / (OMA.S_mo_478101.dyadicDenominator K0 : ℝ) < γ := by
    have hpow : Tendsto (fun k : ℕ => ((n : ℝ) + 1) / ((2 : ℝ) ^ (k + 1))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.div_atTop h2
    obtain ⟨K0, hK0⟩ := (tendsto_order.mp hpow).2 γ hγ_pos |>.exists
    refine ⟨K0, ?_⟩
    simpa [OMA.S_mo_478101.dyadicDenominator] using hK0
  refine ⟨max (M + 2) K0, fun k hk => ?_⟩
  rw [dist_zero_right]
  set d : ℝ := (OMA.S_mo_478101.dyadicDenominator k : ℝ)
  have hd_pos : 0 < d := dyadicDenominator_pos k
  let idx := Fintype.piFinset (fun _ : Fin n => OMA.S_mo_478101.dyadicIndices k)
  let gk : L2 n := ∑ z ∈ idx, (u (latPt n k z) * d⁻¹ ^ n) • transRho n k (latPt n k z)
  have hgk_mem : gk ∈ spanLat n k := by
    refine Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨latPt n k z, latPt_mem_lattice n k z ?_, rfl⟩
    intro i
    exact (Fintype.mem_piFinset.mp hz) i
  refine lt_of_le_of_lt (norm_starProjection_V_le_dist n k uLp gk hgk_mem) ?_
  -- Express gk a.e. as a continuous function gFun
  let gFun : Domain n → ℝ := fun y =>
    ∑ z ∈ idx, u (latPt n k z) * η n (d • (latPt n k z - y))
  have hgk_ae : (gk : Domain n → ℝ) =ᵐ[volume] gFun := by
    have hfin_sum : ∀ s : Finset (Fin n → ℤ),
        ((∑ z ∈ s, (u (latPt n k z) * d⁻¹ ^ n) • transRho n k (latPt n k z) : L2 n) : Domain n → ℝ) =ᵐ[volume]
        fun y => ∑ z ∈ s, u (latPt n k z) * η n (d • (latPt n k z - y)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        exact (Lp.coeFn_zero ℝ 2 (volume : Measure (Domain n))).mono fun y hy => by
          simpa using hy
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        have hmem_a : MemLp (fun y : Domain n => ρFun n k (latPt n k a - y)) 2 volume :=
          ((ρFun_contDiff n k).continuous.comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
            ((ρFun_hasCompactSupport n k).comp_homeomorph (Homeomorph.subLeft (latPt n k a)))
        filter_upwards [Lp.coeFn_add ((u (latPt n k a) * d⁻¹ ^ n) • transRho n k (latPt n k a))
            (∑ z ∈ s, (u (latPt n k z) * d⁻¹ ^ n) • transRho n k (latPt n k z)),
          Lp.coeFn_smul (u (latPt n k a) * d⁻¹ ^ n) (transRho n k (latPt n k a)),
          hmem_a.coeFn_toLp, ih] with y hadd hsmul hto hs
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hs, Finset.sum_cons]
        change (u (latPt n k a) * d⁻¹ ^ n) * (hmem_a.toLp _ : Domain n → ℝ) y + _ = _
        rw [hto, ρFun]
        have hcancel : d⁻¹ ^ n * d ^ n = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hd_pos), one_pow]
        have hterm : (u (latPt n k a) * d⁻¹ ^ n) * (d ^ n * η n (d • (latPt n k a - y))) =
            u (latPt n k a) * η n (d • (latPt n k a - y)) := by
          calc (u (latPt n k a) * d⁻¹ ^ n) * (d ^ n * η n (d • (latPt n k a - y)))
              = u (latPt n k a) * (d⁻¹ ^ n * d ^ n) * η n (d • (latPt n k a - y)) := by ring
            _ = u (latPt n k a) * η n (d • (latPt n k a - y)) := by rw [hcancel, mul_one]
        rw [hterm]
    exact hfin_sum idx
  -- Pointwise bound on |u y - gFun y|
  have hd_step : ((n : ℝ) + 1) / d < γ := by
    have hk0 : K0 ≤ k := le_trans (le_max_right _ _) hk
    have hd_mono : (OMA.S_mo_478101.dyadicDenominator K0 : ℝ) ≤ d := by
      unfold d OMA.S_mo_478101.dyadicDenominator
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) (dyadicDenominator_pos K0) hd_mono) hK0
  have hdiff_zero_outside : ∀ y : Domain n, y ∉ box → u y - gFun y = 0 := by
    intro y hy
    simp only [box, Set.mem_ofPred_eq, not_forall, not_le] at hy
    obtain ⟨i, hi⟩ := hy
    have huy : u y = 0 := hM_supp y ⟨i, by linarith⟩
    have hgy : gFun y = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases heta : η n (d • (latPt n k z - y)) = 0
      · rw [heta, mul_zero]
      · have hcoord : |d * (latPt n k z i - y i)| < 3 / 4 := by
          by_contra hge
          push Not at hge
          exact heta (η_eq_zero_of_exists_coord i (by simpa [PiLp.smul_apply, PiLp.sub_apply] using hge))
        have hd1 : (1 : ℝ) ≤ d := by
          unfold d OMA.S_mo_478101.dyadicDenominator
          have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
          exact_mod_cast this
        have hclose : |latPt n k z i - y i| < 1 := by
          rw [abs_mul, abs_of_pos hd_pos] at hcoord
          nlinarith
        have hzbig : (M - 1 : ℝ) ≤ |latPt n k z i| := by
          have htri : |y i| ≤ |latPt n k z i - y i| + |latPt n k z i| := by
            have heqy : y i = -(latPt n k z i - y i) + latPt n k z i := by ring
            calc |y i| = |-(latPt n k z i - y i) + latPt n k z i| := congrArg abs heqy
              _ ≤ |-(latPt n k z i - y i)| + |latPt n k z i| := abs_add_le _ _
              _ = |latPt n k z i - y i| + |latPt n k z i| := by rw [abs_neg]
          linarith
        rw [hM_supp (latPt n k z) ⟨i, hzbig⟩, zero_mul]
    rw [huy, hgy, sub_zero]
  have hdiff_le_delta : ∀ y : Domain n, y ∈ box → |u y - gFun y| ≤ δ := by
    intro y hy
    have hy_le_k : ∀ i : Fin n, |y i| ≤ (k : ℝ) := fun i => by
      have hkM : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (by omega : M ≤ M + 2) (le_trans (le_max_left _ _) hk)
      exact le_trans (hy i) hkM
    have hsum1 := eta_sum_eq_one hy_le_k
    have hdiff : u y - gFun y = ∑ z ∈ idx, (u y - u (latPt n k z)) * η n (d • (latPt n k z - y)) := by
      have hu1 : u y = ∑ z ∈ idx, u y * η n (d • (latPt n k z - y)) := by
        rw [← Finset.mul_sum, hsum1, mul_one]
      conv_lhs => rw [hu1]
      simp only [gFun, ← Finset.sum_sub_distrib, ← sub_mul]
    rw [hdiff]
    calc |∑ z ∈ idx, (u y - u (latPt n k z)) * η n (d • (latPt n k z - y))|
        ≤ ∑ z ∈ idx, |(u y - u (latPt n k z)) * η n (d • (latPt n k z - y))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ idx, δ * η n (d • (latPt n k z - y)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [abs_mul, abs_of_nonneg (η_nonneg n _)]
          by_cases heta : η n (d • (latPt n k z - y)) = 0
          · rw [heta, mul_zero, mul_zero]
          · refine mul_le_mul_of_nonneg_right ?_ (η_nonneg n _)
            have hdist : dist y (latPt n k z) < γ := by
              rw [dist_eq_norm, EuclideanSpace.norm_eq]
              have hcoord : ∀ i : Fin n, |y i - latPt n k z i| ≤ 1 / d := by
                intro i
                have hc : |d * (latPt n k z i - y i)| < 3 / 4 := by
                  by_contra hge
                  push Not at hge
                  exact heta (η_eq_zero_of_exists_coord i (by simpa [PiLp.smul_apply, PiLp.sub_apply] using hge))
                rw [abs_mul, abs_of_pos hd_pos, abs_sub_comm] at hc
                rw [le_div_iff₀ hd_pos]
                linarith
              have hsq : ∑ i : Fin n, ‖(y - latPt n k z) i‖ ^ 2 ≤ (((n : ℝ) + 1) / d) ^ 2 := by
                calc ∑ i : Fin n, ‖(y - latPt n k z) i‖ ^ 2
                    ≤ ∑ _i : Fin n, (1 / d) ^ 2 := by
                      refine Finset.sum_le_sum fun i _ => ?_
                      rw [PiLp.sub_apply, Real.norm_eq_abs]
                      nlinarith [hcoord i, abs_nonneg (y i - latPt n k z i)]
                  _ = (n : ℝ) * (1 / d) ^ 2 := by simp
                  _ ≤ (((n : ℝ) + 1) / d) ^ 2 := by
                      rw [div_pow, div_pow, one_pow]
                      rw [← mul_div_assoc, mul_one, div_le_div_iff_of_pos_right (pow_pos hd_pos 2)]
                      nlinarith
              calc Real.sqrt (∑ i : Fin n, ‖(y - latPt n k z) i‖ ^ 2)
                  ≤ Real.sqrt ((((n : ℝ) + 1) / d) ^ 2) := Real.sqrt_le_sqrt hsq
                _ = ((n : ℝ) + 1) / d := Real.sqrt_sq (by positivity)
                _ < γ := hd_step
            exact le_of_lt (by simpa [Real.dist_eq] using hγ hdist)
      _ = δ := by rw [← Finset.mul_sum, hsum1, mul_one]
  -- Convert pointwise bound to L² norm bound
  have hnorm_sq : ‖uLp - gk‖ ^ 2 ≤ δ ^ 2 * volBox := by
    have hnorm_eq : ‖uLp - gk‖ ^ 2 = ∫ y : Domain n, (((uLp - gk : L2 n) : Domain n → ℝ) y) ^ 2 ∂volume := by
      have hinner : ‖uLp - gk‖ ^ 2 = ⟪uLp - gk, uLp - gk⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      rw [hinner, L2.inner_def]
      congr 1; ext y; simp [sq]
    rw [hnorm_eq]
    have hae_sub : ((uLp - gk : L2 n) : Domain n → ℝ) =ᵐ[volume] fun y => u y - gFun y := by
      filter_upwards [Lp.coeFn_sub uLp gk, hu_mem.coeFn_toLp, hgk_ae] with y h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hint_eq : ∫ y : Domain n, (((uLp - gk : L2 n) : Domain n → ℝ) y) ^ 2 ∂volume =
        ∫ y : Domain n, (u y - gFun y) ^ 2 ∂volume :=
      integral_congr_ae (hae_sub.mono fun y hy => congrArg (· ^ 2) hy)
    rw [hint_eq]
    have hind : ∀ y : Domain n, (u y - gFun y) ^ 2 ≤ box.indicator (fun _ => δ ^ 2) y := by
      intro y
      by_cases hy : y ∈ box
      · rw [Set.indicator_of_mem hy]
        have := hdiff_le_delta y hy
        nlinarith [sq_abs (u y - gFun y), abs_nonneg (u y - gFun y)]
      · rw [Set.indicator_of_notMem hy, hdiff_zero_outside y hy]
        norm_num
    have hint_diff : Integrable (fun y : Domain n => (u y - gFun y) ^ 2) volume := by
      have hsq_mem : Integrable (fun y : Domain n => (((uLp - gk : L2 n) : Domain n → ℝ) y) ^ 2) volume := by
        simpa [sq] using (Lp.memLp (uLp - gk)).integrable_sq
      exact hsq_mem.congr (hae_sub.mono fun y hy => congrArg (· ^ 2) hy)
    have hint_ind : Integrable (box.indicator fun _ : Domain n => δ ^ 2) volume := by
      rw [integrable_indicator_iff hbox_meas]
      exact integrableOn_const hbox_fin.ne
    calc ∫ y : Domain n, (u y - gFun y) ^ 2 ∂volume
        ≤ ∫ y : Domain n, box.indicator (fun _ => δ ^ 2) y ∂volume :=
          integral_mono hint_diff hint_ind hind
      _ = δ ^ 2 * volBox := by
          rw [integral_indicator_const _ hbox_meas, smul_eq_mul, Measure.real, mul_comm]
  have hnorm_le : ‖uLp - gk‖ ≤ δ * Real.sqrt volBox := by
    have h1 : ‖uLp - gk‖ ≤ Real.sqrt (δ ^ 2 * volBox) :=
      Real.le_sqrt_of_sq_le hnorm_sq
    rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq (le_of_lt hδ_pos)] at h1
    exact h1
  have hlt : δ * Real.sqrt volBox < ε := by
    have hdenom : 0 < 2 * (Real.sqrt volBox + 1) := by positivity
    simp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
    nlinarith [Real.sqrt_nonneg volBox]
  exact lt_of_le_of_lt hnorm_le hlt

lemma strong_convergence_all (n : ℕ) (f : L2 n) :
    Tendsto (fun k => (V n k).toSubmodule.starProjection f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero]; linarith
  obtain ⟨u, hu_supp, hu_dist, hu_cont, hu_lp⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε2
  have hu_mem : MemLp u 2 volume := hu_cont.memLp_of_hasCompactSupport hu_supp
  set uLp : L2 n := hu_mem.toLp u
  have hdist_lp : ‖f - uLp‖ ≤ ε / 2 := by
    have hnorm : ‖f - uLp‖ = (eLpNorm ((f : Domain n → ℝ) - u) 2 volume).toReal := by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f uLp, hu_mem.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply]
    rw [hnorm]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu_dist
    rwa [ENNReal.toReal_ofReal (by linarith)] at hle
  have hconv := Metric.tendsto_atTop.mp (strong_convergence_on_compact_continuous n u hu_cont hu_supp)
    (ε / 2) (by linarith)
  obtain ⟨K, hK⟩ := hconv
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_zero_right]
  have hsplit : (V n k).toSubmodule.starProjection f =
      (V n k).toSubmodule.starProjection (f - uLp) + (V n k).toSubmodule.starProjection uLp := by
    rw [← map_add, sub_add_cancel]
  rw [hsplit]
  have h1 : ‖(V n k).toSubmodule.starProjection (f - uLp)‖ ≤ ‖f - uLp‖ :=
    Submodule.norm_starProjection_apply_le _ _
  have h2 : ‖(V n k).toSubmodule.starProjection uLp‖ < ε / 2 := by
    simpa [dist_zero_right] using hK k hk
  calc ‖(V n k).toSubmodule.starProjection (f - uLp) + (V n k).toSubmodule.starProjection uLp‖
      ≤ ‖(V n k).toSubmodule.starProjection (f - uLp)‖ + ‖(V n k).toSubmodule.starProjection uLp‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

end OMA.X_mo_478101

theorem OMA.solution : type_of% @OMA.S_mo_478101.main := by
  intro n s _hs
  refine ⟨OMA.X_mo_478101.J n s, OMA.X_mo_478101.ρ n, OMA.X_mo_478101.V n, ?_, ?_, ?_, ?_⟩
  · exact OMA.X_mo_478101.ρ_weak_limit n
  · intro k f x
    rfl
  · exact OMA.X_mo_478101.mem_V_iff n s
  · exact OMA.X_mo_478101.strong_convergence_all n
