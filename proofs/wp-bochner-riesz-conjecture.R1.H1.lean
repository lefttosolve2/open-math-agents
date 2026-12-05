import OMAReductions.R_wp_bochner_riesz_conjecture_R1

-- Step wp-bochner-riesz-conjecture.R1.H1
-- Credit: @xor2k

open MeasureTheory Real Complex Set
open scoped FourierTransform ENNReal NNReal

namespace BochnerRiesz1D

private noncomputable def e1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 => x)
  invFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv v := by
    ext i
    fin_cases i
    rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun _ : Fin 1 => x)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]

private noncomputable def mult (δ : ℝ) (ξ : ℝ) : ℂ :=
  (((max (1 - ξ ^ 2) 0) ^ δ : ℝ) : ℂ)

private noncomputable def kernel (δ : ℝ) (x : ℝ) : ℂ :=
  𝓕⁻ (mult δ) x

private lemma continuous_mult {δ : ℝ} (hδ : 0 < δ) : Continuous (mult δ) := by
  unfold mult
  refine Complex.continuous_ofReal.comp ?_
  exact Continuous.rpow_const (Continuous.max (continuous_const.sub (continuous_pow 2)) continuous_const)
    (fun _ => Or.inr (le_of_lt hδ))

private lemma mult_eq_zero_of_one_le_abs {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 1 ≤ |ξ|) :
    mult δ ξ = 0 := by
  unfold mult
  have hle : 1 - ξ ^ 2 ≤ 0 := by
    have : 1 ≤ ξ ^ 2 := by
      have h1 : (1 : ℝ) ^ 2 ≤ |ξ| ^ 2 := pow_le_pow_left₀ (by norm_num) hξ 2
      simpa [sq_abs] using h1
    linarith
  rw [max_eq_right hle, Real.zero_rpow (ne_of_gt hδ), Complex.ofReal_zero]

private lemma integrable_mult {δ : ℝ} (hδ : 0 < δ) : Integrable (mult δ) volume := by
  have hsupp : HasCompactSupport (mult δ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro ξ hξ
    rw [Function.mem_support] at hξ
    by_contra hnot
    rw [Set.mem_Icc] at hnot
    have habs : 1 ≤ |ξ| := by
      rw [le_abs]
      rcases not_and_or.mp hnot with h1 | h1
      · right; linarith
      · left; linarith
    exact hξ (mult_eq_zero_of_one_le_abs hδ habs)
  exact (continuous_mult hδ).integrable_of_hasCompactSupport hsupp

private lemma continuous_kernel {δ : ℝ} (hδ : 0 < δ) : Continuous (kernel δ) := by
  unfold kernel
  have h1 : Continuous (𝓕 (mult δ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner (integrable_mult hδ)
  have heq : 𝓕⁻ (mult δ) = fun x => 𝓕 (mult δ) (-x) := by
    ext x; exact Real.fourierInv_eq_fourier_neg (mult δ) x
  rw [heq]
  exact h1.comp continuous_neg

private lemma kernel_eq_intervalIntegral {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    kernel δ x = ∫ ξ in (-1 : ℝ)..1,
      Complex.exp ((↑(2 * π * x * ξ) : ℂ) * Complex.I) * (((1 - ξ ^ 2) ^ δ : ℝ) : ℂ) := by
  unfold kernel
  rw [Real.fourierInv_eq']
  have h_out : ∀ ξ : ℝ, ξ ∉ Set.Ioc (-1 : ℝ) 1 →
      Complex.exp ((↑(2 * π * inner ℝ ξ x) : ℂ) * Complex.I) • mult δ ξ = 0 := by
    intro ξ hξ
    by_cases hneg1 : ξ = -1
    · subst hneg1
      simp [mult_eq_zero_of_one_le_abs hδ (by norm_num : (1 : ℝ) ≤ |(-1 : ℝ)|)]
    · have habs : 1 ≤ |ξ| := by
        rw [Set.mem_Ioc] at hξ
        rw [le_abs]
        rcases not_and_or.mp hξ with h1 | h1
        · right; linarith
        · left; linarith
      simp [mult_eq_zero_of_one_le_abs hδ habs]
  have hint_eq : (∫ ξ : ℝ, Complex.exp ((↑(2 * π * inner ℝ ξ x) : ℂ) * Complex.I) • mult δ ξ) =
      ∫ ξ in Set.Ioc (-1 : ℝ) 1,
        Complex.exp ((↑(2 * π * inner ℝ ξ x) : ℂ) * Complex.I) • mult δ ξ := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero h_out]
  rw [hint_eq, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with ξ hξ
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), Set.mem_Ioc] at hξ
  have hnn : 0 ≤ 1 - ξ ^ 2 := by nlinarith
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, mult, max_eq_left hnn]
  rw [show 2 * π * (x * ξ) = 2 * π * x * ξ by ring]

private lemma norm_exp_imag (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp_ofReal_mul_I]

private lemma rpow_le_rpow_of_le_one {u a b : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hab : a ≤ b) :
    u ^ b ≤ u ^ a :=
  Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hab

private lemma hasDerivAt_uR {δ ξ : ℝ} (hpos : 0 < 1 - ξ ^ 2) :
    HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ δ) (-2 * δ * ξ * (1 - ξ ^ 2) ^ (δ - 1)) ξ := by
  have hbase : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * ξ) ξ := by
    refine ((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_pow 2 ξ)).congr_deriv ?_
    simp
  refine (hbase.rpow_const (p := δ) (Or.inl (ne_of_gt hpos))).congr_deriv ?_
  ring

private lemma hasDerivAt_uR' {δ ξ : ℝ} (hpos : 0 < 1 - ξ ^ 2) :
    HasDerivAt (fun t : ℝ => -2 * δ * t * (1 - t ^ 2) ^ (δ - 1))
      (-2 * δ * (1 - ξ ^ 2) ^ (δ - 1) + 4 * δ * (δ - 1) * ξ ^ 2 * (1 - ξ ^ 2) ^ (δ - 2)) ξ := by
  have hbase : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * ξ) ξ := by
    refine ((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_pow 2 ξ)).congr_deriv ?_
    simp
  have hrpow := hbase.rpow_const (p := δ - 1) (Or.inl (ne_of_gt hpos))
  have hlin : HasDerivAt (fun t : ℝ => -2 * δ * t) (-2 * δ) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (-2 * δ)
  refine (hlin.mul hrpow).congr_deriv ?_
  have hsub : δ - 1 - 1 = δ - 2 := by ring
  rw [hsub]; ring

private lemma integral_one_sub_rpow_bound {α h : ℝ} (hα : α ≤ 1 / 2) (hh0 : 0 < h) (hh1 : h ≤ 1 / 4) :
    (∫ ξ in (0 : ℝ)..(1 - h), (1 - ξ) ^ (α - 2)) ≤ h ^ (α - 1) / (1 - α) := by
  have hF : ∀ ξ ∈ Set.uIcc (0 : ℝ) (1 - h),
      HasDerivAt (fun t : ℝ => (1 - t) ^ (α - 1) / (1 - α)) ((1 - ξ) ^ (α - 2)) ξ := by
    intro ξ hξ
    rw [Set.uIcc_of_le (by linarith)] at hξ
    have h1ξ : 0 < 1 - ξ := by linarith [hξ.2]
    have hd1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) ξ := by
      simpa using (hasDerivAt_id ξ).const_sub 1
    refine ((hd1.rpow_const (p := α - 1) (Or.inl (ne_of_gt h1ξ))).div_const (1 - α)).congr_deriv ?_
    have hne : 1 - α ≠ 0 := by linarith
    have hsub : α - 1 - 1 = α - 2 := by ring
    rw [hsub]
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ => (1 - t) ^ (α - 2)) (Set.uIcc (0 : ℝ) (1 - h)) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact (continuousOn_const.sub continuousOn_id).rpow_const
      (fun ξ hξ => Or.inl (ne_of_gt (by dsimp; linarith [hξ.2])))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
  simp only [sub_sub_cancel, sub_zero, Real.one_rpow]
  have hdiv_pos : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
  linarith

private lemma integral_one_add_rpow_bound {α h : ℝ} (hα : α ≤ 1 / 2) (hh0 : 0 < h) (hh1 : h ≤ 1 / 4) :
    (∫ ξ in (-1 + h)..(0 : ℝ), (1 + ξ) ^ (α - 2)) ≤ h ^ (α - 1) / (1 - α) := by
  have hF : ∀ ξ ∈ Set.uIcc (-1 + h) (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(1 + t) ^ (α - 1) / (1 - α)) ((1 + ξ) ^ (α - 2)) ξ := by
    intro ξ hξ
    rw [Set.uIcc_of_le (by linarith)] at hξ
    have h1ξ : 0 < 1 + ξ := by linarith [hξ.1]
    have hd1 : HasDerivAt (fun t : ℝ => 1 + t) 1 ξ := by
      simpa using (hasDerivAt_id ξ).const_add 1
    refine (((hd1.rpow_const (p := α - 1) (Or.inl (ne_of_gt h1ξ))).neg).div_const (1 - α)).congr_deriv ?_
    have hne : 1 - α ≠ 0 := by linarith
    have hsub : α - 1 - 1 = α - 2 := by ring
    rw [hsub]
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ => (1 + t) ^ (α - 2)) (Set.uIcc (-1 + h) (0 : ℝ)) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact (continuousOn_const.add continuousOn_id).rpow_const
      (fun ξ hξ => Or.inl (ne_of_gt (by dsimp; linarith [hξ.1])))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
  have hsimp : 1 + (-1 + h) = h := by ring
  rw [hsimp, add_zero, Real.one_rpow, neg_div, neg_div]
  have hdiv_pos : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
  linarith

private lemma mid_u''_integral_bound {δ x : ℝ} (hδ : 0 < δ) (hx : 2 ≤ |x|) :
    let α := min δ (1 / 2)
    let h := 1 / (2 * |x|)
    let Mδ := 2 * δ + 4 * δ * |δ - 1|
    let u'' : ℝ → ℂ := fun ξ =>
      ((-2 * δ * (1 - ξ ^ 2) ^ (δ - 1) + 4 * δ * (δ - 1) * ξ ^ 2 * (1 - ξ ^ 2) ^ (δ - 2) : ℝ) : ℂ)
    let E : ℝ → ℂ := fun ξ => Complex.exp ((↑(2 * π * x * ξ) : ℂ) * Complex.I)
    ‖∫ ξ in (-1 + h)..(1 - h), u'' ξ * E ξ‖ ≤ 2 * Mδ / (1 - α) * h ^ (α - 1) := by
  intro α h Mδ u'' E
  have hα_pos : 0 < α := lt_min hδ (by norm_num)
  have hα_le_half : α ≤ 1 / 2 := min_le_right _ _
  have hα_le_δ : α ≤ δ := min_le_left _ _
  have hMδ_nn : 0 ≤ Mδ := by positivity
  have hx_pos : 0 < |x| := by linarith
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_le : h ≤ 1 / 4 := by
    dsimp only [h]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2 : -1 + h ≤ 1 - h := by linarith
  have hpos_mid : ∀ ξ ∈ Set.Icc (-1 + h) (1 - h), h ≤ 1 - ξ ^ 2 := fun ξ hξ => by
    nlinarith [hξ.1, hξ.2, hh_pos, hh_le]
  have hE_cont : Continuous E := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hu''_cont : ContinuousOn u'' (Set.uIcc (-1 + h) (1 - h)) := by
    rw [Set.uIcc_of_le h2]
    refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_const.mul ((Continuous.continuousOn (continuous_const.sub (continuous_pow 2))).rpow_const
        (fun ξ hξ => Or.inl (ne_of_gt (lt_of_lt_of_le hh_pos (hpos_mid ξ hξ)))))
    · exact ((continuous_const.mul (continuous_pow 2)).continuousOn).mul
        ((Continuous.continuousOn (continuous_const.sub (continuous_pow 2))).rpow_const
          (fun ξ hξ => Or.inl (ne_of_gt (lt_of_lt_of_le hh_pos (hpos_mid ξ hξ)))))
  have hsplit0 : (∫ ξ in (-1 + h)..(1 - h), u'' ξ * E ξ) =
      (∫ ξ in (-1 + h)..(0 : ℝ), u'' ξ * E ξ) + (∫ ξ in (0 : ℝ)..(1 - h), u'' ξ * E ξ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hu''_cont.mul hE_cont.continuousOn).mono (by
        intro ξ hξ; rw [Set.uIcc_of_le (by linarith)] at hξ; rw [Set.uIcc_of_le h2]
        exact ⟨hξ.1, by linarith [hξ.2]⟩)).intervalIntegrable
      ((hu''_cont.mul hE_cont.continuousOn).mono (by
        intro ξ hξ; rw [Set.uIcc_of_le (by linarith)] at hξ; rw [Set.uIcc_of_le h2]
        exact ⟨by linarith [hξ.1], hξ.2⟩)).intervalIntegrable).symm
  have hu''_bound : ∀ ξ ∈ Set.Icc (-1 + h) (1 - h),
      ‖u'' ξ * E ξ‖ ≤ Mδ * (1 - ξ ^ 2) ^ (α - 2) := by
    intro ξ hξ
    have hpos : 0 < 1 - ξ ^ 2 := lt_of_lt_of_le hh_pos (hpos_mid ξ hξ)
    have hle1 : 1 - ξ ^ 2 ≤ 1 := by nlinarith
    have hξ2 : ξ ^ 2 ≤ 1 := by nlinarith [hξ.1, hξ.2, hh_pos]
    rw [norm_mul, norm_exp_imag, mul_one]
    dsimp only [u'']
    rw [Complex.norm_real]
    have h1 : (1 - ξ ^ 2) ^ (δ - 1) ≤ (1 - ξ ^ 2) ^ (α - 2) :=
      rpow_le_rpow_of_le_one hpos hle1 (by linarith)
    have h2' : (1 - ξ ^ 2) ^ (δ - 2) ≤ (1 - ξ ^ 2) ^ (α - 2) :=
      rpow_le_rpow_of_le_one hpos hle1 (by linarith)
    calc |-2 * δ * (1 - ξ ^ 2) ^ (δ - 1) + 4 * δ * (δ - 1) * ξ ^ 2 * (1 - ξ ^ 2) ^ (δ - 2)|
        ≤ |-2 * δ * (1 - ξ ^ 2) ^ (δ - 1)| + |4 * δ * (δ - 1) * ξ ^ 2 * (1 - ξ ^ 2) ^ (δ - 2)| :=
          abs_add_le _ _
      _ = 2 * δ * (1 - ξ ^ 2) ^ (δ - 1) + 4 * δ * |δ - 1| * ξ ^ 2 * (1 - ξ ^ 2) ^ (δ - 2) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hδ,
            abs_of_pos (Real.rpow_pos_of_pos hpos _),
            abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hδ,
            abs_of_nonneg (sq_nonneg ξ), abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      _ ≤ 2 * δ * (1 - ξ ^ 2) ^ (α - 2) + 4 * δ * |δ - 1| * 1 * (1 - ξ ^ 2) ^ (α - 2) := by
          gcongr
      _ = Mδ * (1 - ξ ^ 2) ^ (α - 2) := by dsimp only [Mδ]; ring
  have hI1 : ‖∫ ξ in (-1 + h)..(0 : ℝ), u'' ξ * E ξ‖ ≤ Mδ * (h ^ (α - 1) / (1 - α)) := by
    have hcont_l : ContinuousOn (fun t : ℝ => Mδ * (1 + t) ^ (α - 2)) (Set.uIcc (-1 + h) (0 : ℝ)) := by
      rw [Set.uIcc_of_le (by linarith)]
      exact continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
        (fun ξ hξ => Or.inl (ne_of_gt (by dsimp; linarith [hξ.1]))))
    calc ‖∫ ξ in (-1 + h)..(0 : ℝ), u'' ξ * E ξ‖
        ≤ ∫ ξ in (-1 + h)..(0 : ℝ), ‖u'' ξ * E ξ‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ ξ in (-1 + h)..(0 : ℝ), Mδ * (1 + ξ) ^ (α - 2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (((hu''_cont.mul hE_cont.continuousOn).norm).mono (by
              intro ξ hξ; rw [Set.uIcc_of_le (by linarith)] at hξ; rw [Set.uIcc_of_le h2]
              exact ⟨hξ.1, by linarith [hξ.2]⟩)).intervalIntegrable
            hcont_l.intervalIntegrable
            (fun ξ hξ => by
              have hmid : ξ ∈ Set.Icc (-1 + h) (1 - h) := ⟨hξ.1, by linarith [hξ.2]⟩
              have hge : 1 + ξ ≤ 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
              have hpos : 0 < 1 + ξ := by linarith [hξ.1]
              exact (hu''_bound ξ hmid).trans
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos hge (by linarith)) hMδ_nn))
      _ = Mδ * ∫ ξ in (-1 + h)..(0 : ℝ), (1 + ξ) ^ (α - 2) := intervalIntegral.integral_const_mul _ _
      _ ≤ Mδ * (h ^ (α - 1) / (1 - α)) :=
          mul_le_mul_of_nonneg_left (integral_one_add_rpow_bound hα_le_half hh_pos hh_le) hMδ_nn
  have hI2 : ‖∫ ξ in (0 : ℝ)..(1 - h), u'' ξ * E ξ‖ ≤ Mδ * (h ^ (α - 1) / (1 - α)) := by
    have hcont_r : ContinuousOn (fun t : ℝ => Mδ * (1 - t) ^ (α - 2)) (Set.uIcc (0 : ℝ) (1 - h)) := by
      rw [Set.uIcc_of_le (by linarith)]
      exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        (fun ξ hξ => Or.inl (ne_of_gt (by dsimp; linarith [hξ.2]))))
    calc ‖∫ ξ in (0 : ℝ)..(1 - h), u'' ξ * E ξ‖
        ≤ ∫ ξ in (0 : ℝ)..(1 - h), ‖u'' ξ * E ξ‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ ξ in (0 : ℝ)..(1 - h), Mδ * (1 - ξ) ^ (α - 2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (((hu''_cont.mul hE_cont.continuousOn).norm).mono (by
              intro ξ hξ; rw [Set.uIcc_of_le (by linarith)] at hξ; rw [Set.uIcc_of_le h2]
              exact ⟨by linarith [hξ.1], hξ.2⟩)).intervalIntegrable
            hcont_r.intervalIntegrable
            (fun ξ hξ => by
              have hmid : ξ ∈ Set.Icc (-1 + h) (1 - h) := ⟨by linarith [hξ.1], hξ.2⟩
              have hge : 1 - ξ ≤ 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
              have hpos : 0 < 1 - ξ := by linarith [hξ.2]
              exact (hu''_bound ξ hmid).trans
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos hge (by linarith)) hMδ_nn))
      _ = Mδ * ∫ ξ in (0 : ℝ)..(1 - h), (1 - ξ) ^ (α - 2) := intervalIntegral.integral_const_mul _ _
      _ ≤ Mδ * (h ^ (α - 1) / (1 - α)) :=
          mul_le_mul_of_nonneg_left (integral_one_sub_rpow_bound hα_le_half hh_pos hh_le) hMδ_nn
  rw [hsplit0]
  calc ‖(∫ ξ in (-1 + h)..(0 : ℝ), u'' ξ * E ξ) + ∫ ξ in (0 : ℝ)..(1 - h), u'' ξ * E ξ‖
      ≤ ‖∫ ξ in (-1 + h)..(0 : ℝ), u'' ξ * E ξ‖ + ‖∫ ξ in (0 : ℝ)..(1 - h), u'' ξ * E ξ‖ :=
        norm_add_le _ _
    _ ≤ Mδ * (h ^ (α - 1) / (1 - α)) + Mδ * (h ^ (α - 1) / (1 - α)) := add_le_add hI1 hI2
    _ = 2 * Mδ / (1 - α) * h ^ (α - 1) := by ring

private lemma mid_integral_bound {δ x : ℝ} (hδ : 0 < δ) (hx : 2 ≤ |x|) :
    let α := min δ (1 / 2)
    let h := 1 / (2 * |x|)
    let Mδ := 2 * δ + 4 * δ * |δ - 1|
    ‖∫ ξ in (-1 + h)..(1 - h),
        Complex.exp ((↑(2 * π * x * ξ) : ℂ) * Complex.I) * (((1 - ξ ^ 2) ^ δ : ℝ) : ℂ)‖ ≤
      (1 / π + δ * (2 : ℝ) ^ (1 - α) / π ^ 2 +
        Mδ * (2 : ℝ) ^ (1 - α) / (2 * π ^ 2 * (1 - α))) * |x| ^ (-(1 + α)) := by
  intro α h Mδ
  have hα_pos : 0 < α := lt_min hδ (by norm_num)
  have hα_le_half : α ≤ 1 / 2 := min_le_right _ _
  have hα_le_δ : α ≤ δ := min_le_left _ _
  have hx_pos : 0 < |x| := by linarith
  have hx_ne : x ≠ 0 := abs_pos.mp hx_pos
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_le : h ≤ 1 / 4 := by
    dsimp only [h]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2 : -1 + h ≤ 1 - h := by linarith
  let c : ℂ := (↑(2 * π * x) : ℂ) * Complex.I
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hx_ne))
      Complex.I_ne_zero
  have hc_norm : ‖c‖ = 2 * π * |x| := by
    dsimp only [c]
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  let E : ℝ → ℂ := fun ξ => Complex.exp ((↑(2 * π * x * ξ) : ℂ) * Complex.I)
  let V : ℝ → ℂ := fun ξ => E ξ / c
  have hV_deriv : ∀ ξ : ℝ, HasDerivAt V (E ξ) ξ := fun ξ => by
    have hr : HasDerivAt (fun t : ℝ => 2 * π * x * t) (2 * π * x) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (2 * π * x)
    have hE : HasDerivAt E (c * E ξ) ξ := by
      simpa [E, c, mul_comm] using ((hr.ofReal_comp).mul_const Complex.I).cexp
    simpa [V, mul_div_cancel_left₀ _ hc_ne] using hE.div_const c
  let u : ℝ → ℂ := fun ξ => (((1 - ξ ^ 2) ^ δ : ℝ) : ℂ)
  let u' : ℝ → ℂ := fun ξ => ((-2 * δ * ξ * (1 - ξ ^ 2) ^ (δ - 1) : ℝ) : ℂ)
  let u'' : ℝ → ℂ := fun ξ =>
    ((-2 * δ * (1 - ξ ^ 2) ^ (δ - 1) + 4 * δ * (δ - 1) * ξ ^ 2 * (1 - ξ ^ 2) ^ (δ - 2) : ℝ) : ℂ)
  have hpos_mid : ∀ ξ ∈ Set.Icc (-1 + h) (1 - h), h ≤ 1 - ξ ^ 2 := fun ξ hξ => by
    nlinarith [hξ.1, hξ.2, hh_pos, hh_le]
  have hu_deriv : ∀ ξ ∈ Set.uIcc (-1 + h) (1 - h), HasDerivAt u (u' ξ) ξ := fun ξ hξ => by
    rw [Set.uIcc_of_le h2] at hξ
    exact (hasDerivAt_uR (lt_of_lt_of_le hh_pos (hpos_mid ξ hξ))).ofReal_comp
  have hu'_deriv : ∀ ξ ∈ Set.uIcc (-1 + h) (1 - h), HasDerivAt u' (u'' ξ) ξ := fun ξ hξ => by
    rw [Set.uIcc_of_le h2] at hξ
    exact (hasDerivAt_uR' (lt_of_lt_of_le hh_pos (hpos_mid ξ hξ))).ofReal_comp
  have hE_cont : Continuous E := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hu'_cont : ContinuousOn u' (Set.uIcc (-1 + h) (1 - h)) := by
    rw [Set.uIcc_of_le h2]
    refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    refine ContinuousOn.mul (continuous_const.mul continuous_id).continuousOn ?_
    exact (Continuous.continuousOn (continuous_const.sub (continuous_pow 2))).rpow_const
      (fun ξ hξ => Or.inl (ne_of_gt (lt_of_lt_of_le hh_pos (hpos_mid ξ hξ))))
  have hu''_cont : ContinuousOn u'' (Set.uIcc (-1 + h) (1 - h)) := by
    rw [Set.uIcc_of_le h2]
    refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_const.mul ((Continuous.continuousOn (continuous_const.sub (continuous_pow 2))).rpow_const
        (fun ξ hξ => Or.inl (ne_of_gt (lt_of_lt_of_le hh_pos (hpos_mid ξ hξ)))))
    · exact ((continuous_const.mul (continuous_pow 2)).continuousOn).mul
        ((Continuous.continuousOn (continuous_const.sub (continuous_pow 2))).rpow_const
          (fun ξ hξ => Or.inl (ne_of_gt (lt_of_lt_of_le hh_pos (hpos_mid ξ hξ)))))
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv
    (fun ξ _ => hV_deriv ξ) hu'_cont.intervalIntegrable (hE_cont.intervalIntegrable (-1 + h) (1 - h))
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu'_deriv
    (fun ξ _ => hV_deriv ξ) hu''_cont.intervalIntegrable (hE_cont.intervalIntegrable (-1 + h) (1 - h))
  have hmid_eq : (∫ ξ in (-1 + h)..(1 - h), E ξ * u ξ) =
      (u (1 - h) * V (1 - h) - u (-1 + h) * V (-1 + h)) -
      (u' (1 - h) * V (1 - h) - u' (-1 + h) * V (-1 + h)) / c +
      (∫ ξ in (-1 + h)..(1 - h), u'' ξ * E ξ) / (c ^ 2) := by
    have hcomm : (∫ ξ in (-1 + h)..(1 - h), E ξ * u ξ) = ∫ ξ in (-1 + h)..(1 - h), u ξ * E ξ :=
      intervalIntegral.integral_congr (fun ξ _ => mul_comm _ _)
    have hpull1 : (∫ ξ in (-1 + h)..(1 - h), u' ξ * V ξ) =
        (∫ ξ in (-1 + h)..(1 - h), u' ξ * E ξ) / c := by
      simp_rw [V, ← mul_div_assoc, intervalIntegral.integral_div]
    have hpull2 : (∫ ξ in (-1 + h)..(1 - h), u'' ξ * V ξ) =
        (∫ ξ in (-1 + h)..(1 - h), u'' ξ * E ξ) / c := by
      simp_rw [V, ← mul_div_assoc, intervalIntegral.integral_div]
    rw [hcomm, hibp1, hpull1, hibp2, hpull2]
    ring
  have h2h_rpow : (2 * h) ^ α = |x| ^ (-α) := by
    have h2h_eq : 2 * h = |x|⁻¹ := by dsimp only [h]; field_simp
    rw [h2h_eq, Real.inv_rpow (le_of_lt hx_pos), Real.rpow_neg (le_of_lt hx_pos)]
  have hh_rpow_eq : h ^ (α - 1) * |x| ^ (-2 : ℝ) = (2 : ℝ) ^ (1 - α) * |x| ^ (-(1 + α)) := by
    have hh_eq : h = (2 : ℝ)⁻¹ * |x|⁻¹ := by dsimp only [h]; field_simp
    rw [hh_eq, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), Real.inv_rpow (le_of_lt hx_pos),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (le_of_lt hx_pos),
      mul_assoc, ← Real.rpow_add hx_pos]
    congr 1 <;> congr 1 <;> ring
  have hval_bd : 1 - (1 - h) ^ 2 = h * (2 - h) := by ring
  have hval_bd' : 1 - (-1 + h) ^ 2 = h * (2 - h) := by ring
  have hbd_pos : 0 < h * (2 - h) := by nlinarith
  have hbd_ge_h : h ≤ h * (2 - h) := by nlinarith
  have hbd_le_2h : h * (2 - h) ≤ 2 * h := by nlinarith
  have hbd_le_1 : h * (2 - h) ≤ 1 := by nlinarith
  have hnorm_V : ∀ ξ, ‖V ξ‖ = (2 * π * |x|)⁻¹ := fun ξ => by
    dsimp only [V, E]; rw [norm_div, norm_exp_imag, hc_norm, one_div]
  have hT1 : ‖u (1 - h) * V (1 - h) - u (-1 + h) * V (-1 + h)‖ ≤
      (1 / π) * |x| ^ (-(1 + α)) := by
    have hu_bd : ∀ ξ, 1 - ξ ^ 2 = h * (2 - h) → ‖u ξ‖ ≤ (2 * h) ^ α := fun ξ heq => by
      dsimp only [u]
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hbd_pos) δ)]
      exact (rpow_le_rpow_of_le_one hbd_pos hbd_le_1 hα_le_δ).trans
        (Real.rpow_le_rpow (le_of_lt hbd_pos) hbd_le_2h (le_of_lt hα_pos))
    calc ‖u (1 - h) * V (1 - h) - u (-1 + h) * V (-1 + h)‖
        ≤ ‖u (1 - h) * V (1 - h)‖ + ‖u (-1 + h) * V (-1 + h)‖ := norm_sub_le _ _
      _ = ‖u (1 - h)‖ * (2 * π * |x|)⁻¹ + ‖u (-1 + h)‖ * (2 * π * |x|)⁻¹ := by
          rw [norm_mul, norm_mul, hnorm_V, hnorm_V]
      _ ≤ (2 * h) ^ α * (2 * π * |x|)⁻¹ + (2 * h) ^ α * (2 * π * |x|)⁻¹ := by
          have hinv_nn : 0 ≤ (2 * π * |x|)⁻¹ := by positivity
          exact add_le_add (mul_le_mul_of_nonneg_right (hu_bd _ hval_bd) hinv_nn)
            (mul_le_mul_of_nonneg_right (hu_bd _ hval_bd') hinv_nn)
      _ = (1 / π) * |x| ^ (-(1 + α)) := by
          rw [h2h_rpow, show -(1 + α) = -α + (-1 : ℝ) by ring, Real.rpow_add hx_pos, Real.rpow_neg_one]
          field_simp; ring
  have hT2 : ‖(u' (1 - h) * V (1 - h) - u' (-1 + h) * V (-1 + h)) / c‖ ≤
      (δ * (2 : ℝ) ^ (1 - α) / π ^ 2) * |x| ^ (-(1 + α)) := by
    have hu'_bd : ∀ ξ, |ξ| ≤ 1 → 1 - ξ ^ 2 = h * (2 - h) → ‖u' ξ‖ ≤ 2 * δ * h ^ (α - 1) := by
      intro ξ hξ1 heq
      dsimp only [u']
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hδ,
        abs_of_pos (Real.rpow_pos_of_pos hbd_pos _)]
      have hr1 : (h * (2 - h)) ^ (δ - 1) ≤ (h * (2 - h)) ^ (α - 1) :=
        rpow_le_rpow_of_le_one hbd_pos hbd_le_1 (by linarith)
      have hr2 : (h * (2 - h)) ^ (α - 1) ≤ h ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos hh_pos hbd_ge_h (by linarith)
      calc 2 * δ * |ξ| * (h * (2 - h)) ^ (δ - 1)
          ≤ 2 * δ * 1 * h ^ (α - 1) := by
            have h1 : 2 * δ * |ξ| ≤ 2 * δ * 1 := by nlinarith
            exact mul_le_mul h1 (hr1.trans hr2) (Real.rpow_nonneg (le_of_lt hbd_pos) _) (by positivity)
        _ = 2 * δ * h ^ (α - 1) := by ring
    calc ‖(u' (1 - h) * V (1 - h) - u' (-1 + h) * V (-1 + h)) / c‖
        = ‖u' (1 - h) * V (1 - h) - u' (-1 + h) * V (-1 + h)‖ / (2 * π * |x|) := by
          rw [norm_div, hc_norm]
      _ ≤ (‖u' (1 - h)‖ * (2 * π * |x|)⁻¹ + ‖u' (-1 + h)‖ * (2 * π * |x|)⁻¹) / (2 * π * |x|) := by
          gcongr
          calc ‖u' (1 - h) * V (1 - h) - u' (-1 + h) * V (-1 + h)‖
              ≤ ‖u' (1 - h) * V (1 - h)‖ + ‖u' (-1 + h) * V (-1 + h)‖ := norm_sub_le _ _
            _ = ‖u' (1 - h)‖ * (2 * π * |x|)⁻¹ + ‖u' (-1 + h)‖ * (2 * π * |x|)⁻¹ := by
                rw [norm_mul, norm_mul, hnorm_V, hnorm_V]
      _ ≤ (2 * δ * h ^ (α - 1) * (2 * π * |x|)⁻¹ + 2 * δ * h ^ (α - 1) * (2 * π * |x|)⁻¹) / (2 * π * |x|) := by
          have habs1 : |1 - h| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          have habs2 : |-1 + h| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          gcongr
          · exact hu'_bd _ habs1 hval_bd
          · exact hu'_bd _ habs2 hval_bd'
      _ = (δ / π ^ 2) * (h ^ (α - 1) * |x| ^ (-2 : ℝ)) := by
          rw [Real.rpow_neg (le_of_lt hx_pos), show (|x| ^ (2 : ℝ)) = |x| ^ 2 by norm_cast]
          field_simp; ring
      _ = (δ * (2 : ℝ) ^ (1 - α) / π ^ 2) * |x| ^ (-(1 + α)) := by
          rw [hh_rpow_eq]; ring
  have hT3 : ‖(∫ ξ in (-1 + h)..(1 - h), u'' ξ * E ξ) / (c ^ 2)‖ ≤
      (Mδ * (2 : ℝ) ^ (1 - α) / (2 * π ^ 2 * (1 - α))) * |x| ^ (-(1 + α)) := by
    rw [norm_div, norm_pow, hc_norm]
    have hint := mid_u''_integral_bound hδ hx
    calc ‖∫ ξ in (-1 + h)..(1 - h), u'' ξ * E ξ‖ / (2 * π * |x|) ^ 2
        ≤ (2 * Mδ / (1 - α) * h ^ (α - 1)) / (2 * π * |x|) ^ 2 := by gcongr
      _ = (Mδ / (2 * π ^ 2 * (1 - α))) * (h ^ (α - 1) * |x| ^ (-2 : ℝ)) := by
          rw [Real.rpow_neg (le_of_lt hx_pos), show (|x| ^ (2 : ℝ)) = |x| ^ 2 by norm_cast]
          field_simp
      _ = (Mδ * (2 : ℝ) ^ (1 - α) / (2 * π ^ 2 * (1 - α))) * |x| ^ (-(1 + α)) := by
          rw [hh_rpow_eq]; ring
  change ‖∫ ξ in (-1 + h)..(1 - h), E ξ * u ξ‖ ≤ _
  rw [hmid_eq]
  calc ‖(u (1 - h) * V (1 - h) - u (-1 + h) * V (-1 + h)) -
          (u' (1 - h) * V (1 - h) - u' (-1 + h) * V (-1 + h)) / c +
          (∫ ξ in (-1 + h)..(1 - h), u'' ξ * E ξ) / c ^ 2‖
      ≤ ‖(u (1 - h) * V (1 - h) - u (-1 + h) * V (-1 + h)) -
          (u' (1 - h) * V (1 - h) - u' (-1 + h) * V (-1 + h)) / c‖ +
        ‖(∫ ξ in (-1 + h)..(1 - h), u'' ξ * E ξ) / c ^ 2‖ := norm_add_le _ _
    _ ≤ (‖u (1 - h) * V (1 - h) - u (-1 + h) * V (-1 + h)‖ +
          ‖(u' (1 - h) * V (1 - h) - u' (-1 + h) * V (-1 + h)) / c‖) +
        ‖(∫ ξ in (-1 + h)..(1 - h), u'' ξ * E ξ) / c ^ 2‖ := by
          gcongr; exact norm_sub_le _ _
    _ ≤ (1 / π) * |x| ^ (-(1 + α)) +
          (δ * (2 : ℝ) ^ (1 - α) / π ^ 2) * |x| ^ (-(1 + α)) +
          (Mδ * (2 : ℝ) ^ (1 - α) / (2 * π ^ 2 * (1 - α))) * |x| ^ (-(1 + α)) := by
          gcongr
    _ = _ := by ring

private lemma kernel_decay {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, ∀ x : ℝ, 2 ≤ |x| → ‖kernel δ x‖ ≤ A * |x| ^ (-(1 + min δ (1 / 2))) := by
  set α : ℝ := min δ (1 / 2)
  have hα_pos : 0 < α := lt_min hδ (by norm_num)
  have hα_le_δ : α ≤ δ := min_le_left _ _
  set Mδ : ℝ := 2 * δ + 4 * δ * |δ - 1|
  set A : ℝ := 1 + 1 / π + δ * (2 : ℝ) ^ (1 - α) / π ^ 2 +
      Mδ * (2 : ℝ) ^ (1 - α) / (2 * π ^ 2 * (1 - α))
  refine ⟨A, fun x hx => ?_⟩
  have hx_pos : 0 < |x| := by linarith
  set h : ℝ := 1 / (2 * |x|)
  have hh_pos : 0 < h := by positivity
  have hh_le : h ≤ 1 / 4 := by
    dsimp only [h]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1 : (-1 : ℝ) ≤ -1 + h := by linarith
  have h2 : -1 + h ≤ 1 - h := by linarith
  have h3 : 1 - h ≤ (1 : ℝ) := by linarith
  let f : ℝ → ℂ := fun ξ =>
    Complex.exp ((↑(2 * π * x * ξ) : ℂ) * Complex.I) * (((1 - ξ ^ 2) ^ δ : ℝ) : ℂ)
  have hf_cont : ContinuousOn f (Set.Icc (-1) 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).continuousOn
    · refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
      exact (Continuous.rpow_const (continuous_const.sub (continuous_pow 2))
        (fun _ => Or.inr (le_of_lt hδ))).continuousOn
  have hsplit1 : (∫ ξ in (-1 : ℝ)..1, f ξ) =
      (∫ ξ in (-1 : ℝ)..(-1 + h), f ξ) + (∫ ξ in (-1 + h)..1, f ξ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.mono (by intro ξ hξ; rw [Set.uIcc_of_le h1] at hξ; exact ⟨hξ.1, by linarith [hξ.2]⟩)).intervalIntegrable
      (hf_cont.mono (by intro ξ hξ; rw [Set.uIcc_of_le (by linarith)] at hξ; exact ⟨by linarith [hξ.1], hξ.2⟩)).intervalIntegrable).symm
  have hsplit2 : (∫ ξ in (-1 + h)..1, f ξ) =
      (∫ ξ in (-1 + h)..(1 - h), f ξ) + (∫ ξ in (1 - h)..1, f ξ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.mono (by intro ξ hξ; rw [Set.uIcc_of_le h2] at hξ; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)).intervalIntegrable
      (hf_cont.mono (by intro ξ hξ; rw [Set.uIcc_of_le h3] at hξ; exact ⟨by linarith [hξ.1], hξ.2⟩)).intervalIntegrable).symm
  have hker : kernel δ x = (∫ ξ in (-1 : ℝ)..(-1 + h), f ξ) +
      (∫ ξ in (-1 + h)..(1 - h), f ξ) + (∫ ξ in (1 - h)..1, f ξ) := by
    rw [kernel_eq_intervalIntegral hδ x, hsplit1, hsplit2, add_assoc]
  have h_h_mul : (2 * h) ^ α * h = (1 / 2) * |x| ^ (-(1 + α)) := by
    have h2h_eq : 2 * h = |x|⁻¹ := by dsimp only [h]; field_simp
    rw [h2h_eq, show -(1 + α) = -α + (-1 : ℝ) by ring, Real.rpow_add hx_pos,
      Real.inv_rpow (le_of_lt hx_pos), Real.rpow_neg (le_of_lt hx_pos), Real.rpow_neg_one]
    dsimp only [h]; ring
  have hI_left : ‖∫ ξ in (-1 : ℝ)..(-1 + h), f ξ‖ ≤ (1 / 2) * |x| ^ (-(1 + α)) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := -1 + h)
      (f := f) (C := (2 * h) ^ α) (fun ξ hξ => by
        rw [Set.uIoc_of_le h1, Set.mem_Ioc] at hξ
        have hpos : 0 < 1 - ξ ^ 2 := by nlinarith
        have hle1 : 1 - ξ ^ 2 ≤ 1 := by nlinarith
        have hle2h : 1 - ξ ^ 2 ≤ 2 * h := by nlinarith
        dsimp only [f]
        rw [norm_mul, norm_exp_imag, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hpos) δ)]
        exact (rpow_le_rpow_of_le_one hpos hle1 hα_le_δ).trans
          (Real.rpow_le_rpow (le_of_lt hpos) hle2h (le_of_lt hα_pos)))
    have hsub : |(-1 + h) - (-1)| = h := by rw [show (-1 + h) - (-1) = h by ring, abs_of_pos hh_pos]
    rw [hsub, h_h_mul] at hb
    exact hb
  have hI_right : ‖∫ ξ in (1 - h)..1, f ξ‖ ≤ (1 / 2) * |x| ^ (-(1 + α)) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - h) (b := (1 : ℝ))
      (f := f) (C := (2 * h) ^ α) (fun ξ hξ => by
        rw [Set.uIoc_of_le h3, Set.mem_Ioc] at hξ
        have hnn : 0 ≤ 1 - ξ ^ 2 := by nlinarith
        have hle1 : 1 - ξ ^ 2 ≤ 1 := by nlinarith
        have hle2h : 1 - ξ ^ 2 ≤ 2 * h := by nlinarith
        dsimp only [f]
        rw [norm_mul, norm_exp_imag, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hnn δ)]
        by_cases h0 : 1 - ξ ^ 2 = 0
        · rw [h0, Real.zero_rpow (ne_of_gt hδ)]; positivity
        · have hpos : 0 < 1 - ξ ^ 2 := lt_of_le_of_ne hnn (Ne.symm h0)
          exact (rpow_le_rpow_of_le_one hpos hle1 hα_le_δ).trans
            (Real.rpow_le_rpow (le_of_lt hpos) hle2h (le_of_lt hα_pos)))
    have hsub : |(1 : ℝ) - (1 - h)| = h := by rw [show (1 : ℝ) - (1 - h) = h by ring, abs_of_pos hh_pos]
    rw [hsub, h_h_mul] at hb
    exact hb
  have hI_mid := mid_integral_bound hδ hx
  rw [hker]
  calc ‖(∫ ξ in (-1 : ℝ)..(-1 + h), f ξ) + (∫ ξ in (-1 + h)..(1 - h), f ξ) +
          (∫ ξ in (1 - h)..1, f ξ)‖
      ≤ ‖(∫ ξ in (-1 : ℝ)..(-1 + h), f ξ) + (∫ ξ in (-1 + h)..(1 - h), f ξ)‖ +
        ‖∫ ξ in (1 - h)..1, f ξ‖ := norm_add_le _ _
    _ ≤ (‖∫ ξ in (-1 : ℝ)..(-1 + h), f ξ‖ + ‖∫ ξ in (-1 + h)..(1 - h), f ξ‖) +
        ‖∫ ξ in (1 - h)..1, f ξ‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ((1 / 2) * |x| ^ (-(1 + α)) +
          (1 / π + δ * (2 : ℝ) ^ (1 - α) / π ^ 2 +
            Mδ * (2 : ℝ) ^ (1 - α) / (2 * π ^ 2 * (1 - α))) * |x| ^ (-(1 + α))) +
        (1 / 2) * |x| ^ (-(1 + α)) := by gcongr
    _ = A * |x| ^ (-(1 + α)) := by dsimp only [A]; ring

private lemma integrable_kernel {δ : ℝ} (hδ : 0 < δ) : Integrable (kernel δ) volume := by
  obtain ⟨A, hA⟩ := kernel_decay hδ
  set α : ℝ := min δ (1 / 2)
  have hα_pos : 0 < α := lt_min hδ (by norm_num)
  have hcont : Continuous (kernel δ) := continuous_kernel hδ
  have hmid : IntegrableOn (kernel δ) (Set.Icc (-2 : ℝ) 2) volume :=
    hcont.integrableOn_Icc
  have hpos : IntegrableOn (kernel δ) (Set.Ioi (2 : ℝ)) volume := by
    have hdom : IntegrableOn (fun x : ℝ => A * x ^ (-(1 + α))) (Set.Ioi (2 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul A
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Set.mem_Ioi] at hx
    have habs : |x| = x := abs_of_pos (by linarith)
    simpa [habs] using hA x (by rw [habs]; linarith)
  have hneg : IntegrableOn (kernel δ) (Set.Iio (-2 : ℝ)) volume := by
    have hdom : IntegrableOn (fun x : ℝ => A * (-x) ^ (-(1 + α))) (Set.Iio (-2 : ℝ)) volume := by
      have h1 : IntegrableOn (fun x : ℝ => A * x ^ (-(1 + α))) (Set.Ioi (2 : ℝ)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul A
      have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg volume
      have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (2 : ℝ) = Set.Iio (-2 : ℝ) := by
        ext x; simp [lt_neg]
      rw [← hpre]
      exact (hmp.restrict_preimage measurableSet_Ioi).integrable_comp_emb
        (Homeomorph.neg ℝ).measurableEmbedding |>.mpr h1
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    rw [Set.mem_Iio] at hx
    have habs : |x| = -x := abs_of_neg (by linarith)
    simpa [habs] using hA x (by rw [habs]; linarith)
  have hunion : Set.Iio (-2 : ℝ) ∪ Set.Icc (-2 : ℝ) 2 ∪ Set.Ioi (2 : ℝ) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases h1 : x < -2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x ≤ 2
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (by linarith)
  rw [← integrableOn_univ, ← hunion]
  exact (hneg.union hmid).union hpos

private lemma fourierInv_mul_eq_conv {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℂ}
    (hg : Integrable g volume) (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ => mult δ ξ * 𝓕 g ξ) x = ∫ y : ℝ, kernel δ y * g (x - y) := by
  have h1 : 𝓕⁻ (fun ξ : ℝ => mult δ ξ * 𝓕 g ξ) x =
      ∫ ξ : ℝ, ∫ y : ℝ,
        (Complex.exp ((↑(2 * π * (ξ * x)) : ℂ) * Complex.I) * mult δ ξ) *
        (Complex.exp ((↑(-2 * π * (y * ξ)) : ℂ) * Complex.I) * g y) := by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [Real.fourier_eq']
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have hm1 : x * ξ = ξ * x := mul_comm x ξ
    have hm2 : ξ * y = y * ξ := mul_comm ξ y
    rw [hm1, hm2]
  have hprod : Integrable (Function.uncurry fun ξ y : ℝ =>
      (Complex.exp ((↑(2 * π * (ξ * x)) : ℂ) * Complex.I) * mult δ ξ) *
      (Complex.exp ((↑(-2 * π * (y * ξ)) : ℂ) * Complex.I) * g y)) (volume.prod volume) := by
    have hdom : Integrable (fun z : ℝ × ℝ => ‖mult δ z.1‖ * ‖g z.2‖) (volume.prod volume) :=
      (integrable_mult hδ).norm.mul_prod hg.norm
    have hmeas : AEStronglyMeasurable (Function.uncurry fun ξ y : ℝ =>
        (Complex.exp ((↑(2 * π * (ξ * x)) : ℂ) * Complex.I) * mult δ ξ) *
        (Complex.exp ((↑(-2 * π * (y * ξ)) : ℂ) * Complex.I) * g y)) (volume.prod volume) := by
      have hm1 : Continuous (fun z : ℝ × ℝ =>
          Complex.exp ((↑(2 * π * (z.1 * x)) : ℂ) * Complex.I) * mult δ z.1) :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_fst.mul continuous_const))).mul continuous_const)).mul
          ((continuous_mult hδ).comp continuous_fst)
      have hm2 : Continuous (fun z : ℝ × ℝ =>
          Complex.exp ((↑(-2 * π * (z.2 * z.1)) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_snd.mul continuous_fst))).mul continuous_const)
      have hmg : AEStronglyMeasurable (fun z : ℝ × ℝ => g z.2) (volume.prod volume) :=
        hg.aestronglyMeasurable.comp_snd
      exact hm1.aestronglyMeasurable.mul (hm2.aestronglyMeasurable.mul hmg)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, norm_mul, norm_exp_imag, norm_exp_imag, one_mul, one_mul]
  rw [h1, integral_integral_swap hprod]
  have h2 : (∫ y : ℝ, ∫ ξ : ℝ,
      (Complex.exp ((↑(2 * π * (ξ * x)) : ℂ) * Complex.I) * mult δ ξ) *
      (Complex.exp ((↑(-2 * π * (y * ξ)) : ℂ) * Complex.I) * g y)) =
      ∫ y : ℝ, kernel δ (x - y) * g y := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have hker_y : kernel δ (x - y) =
        ∫ ξ : ℝ, Complex.exp ((↑(2 * π * (ξ * (x - y))) : ℂ) * Complex.I) * mult δ ξ := by
      unfold kernel
      rw [Real.fourierInv_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [mul_comm (x - y) ξ]
    rw [hker_y, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hexp : Complex.exp ((↑(2 * π * (ξ * x)) : ℂ) * Complex.I) *
        Complex.exp ((↑(-2 * π * (y * ξ)) : ℂ) * Complex.I) =
        Complex.exp ((↑(2 * π * (ξ * (x - y))) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (Complex.exp ((↑(2 * π * (ξ * x)) : ℂ) * Complex.I) * mult δ ξ) *
          (Complex.exp ((↑(-2 * π * (y * ξ)) : ℂ) * Complex.I) * g y)
        = (Complex.exp ((↑(2 * π * (ξ * x)) : ℂ) * Complex.I) *
            Complex.exp ((↑(-2 * π * (y * ξ)) : ℂ) * Complex.I)) * mult δ ξ * g y := by ring
      _ = Complex.exp ((↑(2 * π * (ξ * (x - y))) : ℂ) * Complex.I) * mult δ ξ * g y := by
          rw [hexp]
  rw [h2]
  have hsub := integral_sub_left_eq_self (fun y : ℝ => kernel δ (x - y) * g y) volume x
  simpa [sub_sub_cancel] using hsub.symm

private lemma young_conv_L1_Lp {K g : ℝ → ℂ} {p : ℝ} (hp : 1 < p)
    (hK : Integrable K volume) (hK_cont : Continuous K) (hg : Continuous g) :
    eLpNorm (fun x : ℝ => ∫ y : ℝ, K y * g (x - y)) (ENNReal.ofReal p) volume ≤
      (∫⁻ y : ℝ, ‖K y‖ₑ ∂volume) * eLpNorm g (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have hp_netop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (le_of_lt hp_pos)
  set q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp only [q]
    field_simp
    ring
  set M : ℝ≥0∞ := ∫⁻ y : ℝ, ‖K y‖ₑ ∂volume
  have hK_meas : Measurable (fun y : ℝ => ‖K y‖ₑ) := hK_cont.measurable.enorm
  have hpt : ∀ x : ℝ, ‖∫ y : ℝ, K y * g (x - y)‖ₑ ^ p ≤
      (∫⁻ y : ℝ, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ p ∂volume) * M ^ (p / q) := by
    intro x
    have h1 : ‖∫ y : ℝ, K y * g (x - y)‖ₑ ≤
        ∫⁻ y : ℝ, (‖K y‖ₑ ^ (1 / p) * ‖g (x - y)‖ₑ) * (‖K y‖ₑ ^ (1 / q)) ∂volume := by
      calc ‖∫ y : ℝ, K y * g (x - y)‖ₑ
          ≤ ∫⁻ y : ℝ, ‖K y * g (x - y)‖ₑ ∂volume := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ y : ℝ, (‖K y‖ₑ ^ (1 / p) * ‖g (x - y)‖ₑ) * (‖K y‖ₑ ^ (1 / q)) ∂volume := by
            refine lintegral_congr (fun y => ?_)
            rw [enorm_mul]
            have hadd : ‖K y‖ₑ ^ (1 / p) * ‖K y‖ₑ ^ (1 / q) = ‖K y‖ₑ := by
              rw [← ENNReal.rpow_add_of_nonneg (x := ‖K y‖ₑ) (1 / p) (1 / q) (by positivity) (by positivity),
                one_div, one_div, hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
            calc ‖K y‖ₑ * ‖g (x - y)‖ₑ
                = (‖K y‖ₑ ^ (1 / p) * ‖K y‖ₑ ^ (1 / q)) * ‖g (x - y)‖ₑ := by rw [hadd]
              _ = (‖K y‖ₑ ^ (1 / p) * ‖g (x - y)‖ₑ) * ‖K y‖ₑ ^ (1 / q) := by ring
    have hf_meas : AEMeasurable (fun y : ℝ => ‖K y‖ₑ ^ (1 / p) * ‖g (x - y)‖ₑ) volume :=
      (hK_meas.pow_const _).aemeasurable.mul
        ((hg.comp (continuous_const.sub continuous_id)).measurable.enorm.aemeasurable)
    have hq_meas : AEMeasurable (fun y : ℝ => ‖K y‖ₑ ^ (1 / q)) volume :=
      (hK_meas.pow_const _).aemeasurable
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf_meas hq_meas
    have h2 : ‖∫ y : ℝ, K y * g (x - y)‖ₑ ≤
        (∫⁻ y : ℝ, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ p ∂volume) ^ (1 / p) * M ^ (1 / q) := by
      refine h1.trans (hhold.trans_eq ?_)
      congr 1
      · congr 1
        refine lintegral_congr (fun y => ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hp_pos),
          ← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hp_pos), ENNReal.rpow_one]
      · congr 1
        refine lintegral_congr (fun y => ?_)
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hq_pos), ENNReal.rpow_one]
    calc ‖∫ y : ℝ, K y * g (x - y)‖ₑ ^ p
        ≤ ((∫⁻ y : ℝ, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ p ∂volume) ^ (1 / p) * M ^ (1 / q)) ^ p :=
          ENNReal.rpow_le_rpow h2 (le_of_lt hp_pos)
      _ = (∫⁻ y : ℝ, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ p ∂volume) * M ^ (p / q) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hp_pos),
            ← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hp_pos), ENNReal.rpow_one,
            ← ENNReal.rpow_mul, one_div_mul_eq_div]
  have hprod_meas : AEMeasurable (Function.uncurry fun x y : ℝ => ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ p)
      (volume.prod volume) := by
    have h1 : Measurable (fun z : ℝ × ℝ => ‖K z.2‖ₑ) := hK_meas.comp measurable_snd
    have h2 : Measurable (fun z : ℝ × ℝ => ‖g (z.1 - z.2)‖ₑ ^ p) :=
      ((hg.comp (continuous_fst.sub continuous_snd)).measurable.enorm).pow_const p
    exact (h1.mul h2).aemeasurable
  have hint_bound : (∫⁻ x : ℝ, ‖∫ y : ℝ, K y * g (x - y)‖ₑ ^ p ∂volume) ≤
      M ^ p * ∫⁻ x : ℝ, ‖g x‖ₑ ^ p ∂volume := by
    calc (∫⁻ x : ℝ, ‖∫ y : ℝ, K y * g (x - y)‖ₑ ^ p ∂volume)
        ≤ ∫⁻ x : ℝ, (∫⁻ y : ℝ, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ p ∂volume) * M ^ (p / q) ∂volume :=
          lintegral_mono hpt
      _ = (∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ p ∂volume ∂volume) * M ^ (p / q) :=
          lintegral_mul_const' _ _ (by
            have hMtop : M ≠ ∞ := ne_of_lt hK.2
            exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hMtop)
      _ = (∫⁻ y : ℝ, ∫⁻ x : ℝ, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ p ∂volume ∂volume) * M ^ (p / q) := by
          rw [lintegral_lintegral_swap hprod_meas]
      _ = (∫⁻ y : ℝ, ‖K y‖ₑ * ∫⁻ x : ℝ, ‖g x‖ₑ ^ p ∂volume ∂volume) * M ^ (p / q) := by
          congr 1
          refine lintegral_congr (fun y => ?_)
          have hmeas_y : Measurable (fun x : ℝ => ‖g (x - y)‖ₑ ^ p) :=
            ((hg.comp (continuous_id.sub continuous_const)).measurable.enorm).pow_const p
          rw [lintegral_const_mul _ hmeas_y,
            lintegral_sub_right_eq_self (fun x => ‖g x‖ₑ ^ p) y]
      _ = (M * ∫⁻ x : ℝ, ‖g x‖ₑ ^ p ∂volume) * M ^ (p / q) := by
          rw [lintegral_mul_const _ hK_meas]
      _ = (M * M ^ (p / q)) * ∫⁻ x : ℝ, ‖g x‖ₑ ^ p ∂volume := by ring
      _ = M ^ p * ∫⁻ x : ℝ, ‖g x‖ₑ ^ p ∂volume := by
          congr 1
          have hexp : 1 + p / q = p := by
            dsimp only [q]
            field_simp
            ring
          calc M * M ^ (p / q)
              = M ^ (1 : ℝ) * M ^ (p / q) := by rw [ENNReal.rpow_one]
            _ = M ^ (1 + p / q) :=
                (ENNReal.rpow_add_of_nonneg (x := M) 1 (p / q) zero_le_one (by positivity)).symm
            _ = M ^ p := by rw [hexp]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hp_netop,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hp_netop, hp_toReal]
  calc (∫⁻ x : ℝ, ‖∫ y : ℝ, K y * g (x - y)‖ₑ ^ p ∂volume) ^ (1 / p)
      ≤ (M ^ p * ∫⁻ x : ℝ, ‖g x‖ₑ ^ p ∂volume) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint_bound (by positivity)
    _ = M * (∫⁻ x : ℝ, ‖g x‖ₑ ^ p ∂volume) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt hp_pos), ENNReal.rpow_one]

end BochnerRiesz1D

theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R1.H1 := by
  intro p δ hp hδ
  have hK : Integrable (BochnerRiesz1D.kernel δ) volume := BochnerRiesz1D.integrable_kernel hδ
  have hK_cont : Continuous (BochnerRiesz1D.kernel δ) := BochnerRiesz1D.continuous_kernel hδ
  set M : ℝ≥0∞ := ∫⁻ y : ℝ, ‖BochnerRiesz1D.kernel δ y‖ₑ ∂volume
  have hM_ne_top : M ≠ ∞ := ne_of_lt hK.2
  refine ⟨M.toNNReal, fun f => ?_⟩
  rw [ENNReal.coe_toNNReal hM_ne_top]
  let e1 := BochnerRiesz1D.e1
  have hmp : MeasurePreserving e1 volume volume := e1.measurePreserving
  let g : ℝ → ℂ := (f : EuclideanSpace ℝ (Fin 1) → ℂ) ∘ e1
  have hg_cont : Continuous g := f.continuous.comp e1.continuous
  have hg_int : Integrable g volume :=
    (hmp.integrable_comp_emb e1.toHomeomorph.measurableEmbedding).mpr f.integrable
  let T_euc : EuclideanSpace ℝ (Fin 1) → ℂ :=
    𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin 1) =>
      (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin 1) → ℂ) ξ)
  have hT_comp : T_euc ∘ e1 = fun x : ℝ => ∫ y : ℝ, BochnerRiesz1D.kernel δ y * g (x - y) := by
    ext x
    dsimp only [Function.comp_apply, T_euc]
    rw [← Real.fourierInv_comp_linearIsometry e1]
    have harg : (fun ξ : EuclideanSpace ℝ (Fin 1) =>
        (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin 1) → ℂ) ξ) ∘ e1 =
        (fun ξ : ℝ => BochnerRiesz1D.mult δ ξ * 𝓕 g ξ) := by
      ext ξ
      simp only [Function.comp_apply, BochnerRiesz1D.mult]
      rw [e1.norm_map ξ, Real.norm_eq_abs, sq_abs]
      congr 1
      exact (Real.fourier_comp_linearIsometry e1 (f : EuclideanSpace ℝ (Fin 1) → ℂ) ξ).symm
    rw [harg]
    exact BochnerRiesz1D.fourierInv_mul_eq_conv hδ hg_int x
  have hT_cont : Continuous T_euc := by
    have hprod_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 1) =>
        (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin 1) → ℂ) ξ) volume := by
      have harg_int : Integrable (fun ξ : ℝ => BochnerRiesz1D.mult δ ξ * 𝓕 g ξ) volume := by
        have hF_bdd : ∃ B : ℝ, ∀ ξ : ℝ, ‖𝓕 g ξ‖ ≤ B := by
          refine ⟨∫ y : ℝ, ‖g y‖, fun ξ => ?_⟩
          rw [Real.fourier_eq']
          calc ‖∫ y : ℝ, Complex.exp ((↑(-2 * π * inner ℝ y ξ) : ℂ) * Complex.I) • g y‖
              ≤ ∫ y : ℝ, ‖Complex.exp ((↑(-2 * π * inner ℝ y ξ) : ℂ) * Complex.I) • g y‖ :=
                norm_integral_le_integral_norm _
            _ = ∫ y : ℝ, ‖g y‖ := by
                refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
                dsimp only
                rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        obtain ⟨B, hB⟩ := hF_bdd
        have hF_cont : Continuous (𝓕 g) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            continuous_inner hg_int
        refine ((BochnerRiesz1D.integrable_mult hδ).norm.const_mul (max B 0)).mono'
          ((BochnerRiesz1D.continuous_mult hδ).mul hF_cont).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => ?_)
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hB ξ).trans (le_max_left _ _)) (norm_nonneg _)
      have hcomp_eq : (fun ξ : EuclideanSpace ℝ (Fin 1) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin 1) → ℂ) ξ) =
          (fun ξ : ℝ => BochnerRiesz1D.mult δ ξ * 𝓕 g ξ) ∘ e1.symm := by
        ext ξ
        simp only [Function.comp_apply, BochnerRiesz1D.mult]
        have h1 : e1 (e1.symm ξ) = ξ := e1.apply_symm_apply ξ
        have h2 : ‖e1.symm ξ‖ = ‖ξ‖ := e1.symm.norm_map ξ
        rw [Real.norm_eq_abs] at h2
        rw [← h2, sq_abs]
        congr 1
        have h3 := Real.fourier_comp_linearIsometry e1 (f : EuclideanSpace ℝ (Fin 1) → ℂ) (e1.symm ξ)
        rw [h1] at h3
        exact h3.symm
      rw [hcomp_eq]
      exact (e1.symm.measurePreserving.integrable_comp_emb
        e1.symm.toHomeomorph.measurableEmbedding).mpr harg_int
    have h1 : Continuous (𝓕 (fun ξ : EuclideanSpace ℝ (Fin 1) =>
        (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin 1) → ℂ) ξ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        continuous_inner hprod_int
    have heq : T_euc = fun x => 𝓕 (fun ξ : EuclideanSpace ℝ (Fin 1) =>
        (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin 1) → ℂ) ξ) (-x) := by
      ext x; exact Real.fourierInv_eq_fourier_neg _ x
    rw [heq]
    exact h1.comp continuous_neg
  have hlhs : eLpNorm T_euc (ENNReal.ofReal p) volume =
      eLpNorm (T_euc ∘ e1) (ENNReal.ofReal p) volume :=
    (eLpNorm_comp_measurePreserving hT_cont.aestronglyMeasurable hmp).symm
  have hrhs : eLpNorm (f : EuclideanSpace ℝ (Fin 1) → ℂ) (ENNReal.ofReal p) volume =
      eLpNorm g (ENNReal.ofReal p) volume :=
    (eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable hmp).symm
  rw [hlhs, hrhs, hT_comp]
  exact BochnerRiesz1D.young_conv_L1_Lp hp hK hK_cont hg_cont
