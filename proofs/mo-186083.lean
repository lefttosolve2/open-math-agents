import OMAStatements.S_mo_186083

open MeasureTheory Set OMA.S_mo_186083

namespace OMA.X_mo_186083

noncomputable def peak (δ x : ℝ) : ℝ := max 0 (1 - |x| / δ)

noncomputable def plateau (x : ℝ) : ℝ := max 0 (min 1 (3 - |x - 10|)) / 2

lemma continuous_peak (δ : ℝ) : Continuous (peak δ) := by
  unfold peak
  fun_prop

lemma continuous_plateau : Continuous plateau := by
  unfold plateau
  fun_prop

lemma peak_zero {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x|) : peak δ x = 0 := by
  unfold peak
  exact max_eq_left (sub_nonpos.mpr (le_div_iff₀ hδ |>.mpr (by simpa using hx)))

lemma plateau_zero {x : ℝ} (hx : x ≤ 7) : plateau x = 0 := by
  have h : 3 ≤ |x - 10| := by linarith [neg_le_abs (x - 10)]
  unfold plateau
  rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h)), zero_div]

lemma plateau_le (x : ℝ) : plateau x ≤ 1 / 2 := by
  unfold plateau
  exact div_le_div_of_nonneg_right (max_le (by norm_num) (min_le_left _ _)) (by norm_num)

lemma plateau_eq {x : ℝ} (hx : |x - 10| ≤ 2) : plateau x = 1 / 2 := by
  have h : 1 ≤ 3 - |x - 10| := by linarith
  unfold plateau
  rw [min_eq_left h, max_eq_right (by norm_num)]

lemma peak_mollify_le (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hnonneg : ∀ t, 0 ≤ φ t) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (hmax : ∀ t ∈ Icc (-1 : ℝ) 1, φ t ≤ B) (x : ℝ) :
    mollify φ (peak δ) x ≤ 2 * δ * B := by
  let I := Icc (x - δ) (x + δ)
  let g := I.indicator (fun _ => B)
  have hg : Integrable g := by
    exact (integrableOn_const ((isCompact_Icc (a := x - δ) (b := x + δ)).measure_lt_top.ne)
      : IntegrableOn (fun _ : ℝ => B) I).integrable_indicator measurableSet_Icc
  have hfi : IntegrableOn (fun y => φ y * peak δ (x - y)) (Ioc (-1 : ℝ) 1) :=
    (hφ.mul ((continuous_peak δ).comp (continuous_const.sub continuous_id))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  unfold mollify
  rw [intervalIntegral.integral_of_le (by norm_num)]
  calc
    _ ≤ ∫ y in Ioc (-1 : ℝ) 1, g y := by
      apply setIntegral_mono_on hfi hg.integrableOn measurableSet_Ioc
      intro y hy
      by_cases h : y ∈ I
      · rw [show g y = B from indicator_of_mem h _]
        have hpeak : peak δ (x - y) ≤ 1 := by
          unfold peak
          exact max_le (by norm_num) (by linarith [div_nonneg (abs_nonneg (x - y)) hδ.le])
        exact (mul_le_mul_of_nonneg_left hpeak (hnonneg y)).trans
          (by simpa using hmax y (Ioc_subset_Icc_self hy))
      · have hh : δ ≤ |x - y| := by
          by_contra! hlt
          have hp := abs_lt.mp hlt
          apply h
          exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
        rw [show g y = 0 from indicator_of_notMem h _, peak_zero hδ hh, mul_zero]
    _ ≤ ∫ y, g y := by
      apply setIntegral_le_integral hg
      exact Filter.Eventually.of_forall fun y => indicator_nonneg (fun _ _ => hB) y
    _ = 2 * δ * B := by
      unfold g I
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith)]
      ring

end OMA.X_mo_186083

open OMA.X_mo_186083

theorem OMA.solution : type_of% @OMA.S_mo_186083.main := by
  intro φ hs hnonneg _ hnorm
  have hφ := hs.continuous
  obtain ⟨t, ht, htmax⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, by norm_num⟩ hφ.continuousOn
  let B := max 1 (φ t)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let δ := 1 / (4 * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    have hlarge : 1 ≤ 4 * B := by linarith [le_max_left 1 (φ t)]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa using hlarge)
  let f : ℝ → ℝ := fun x => peak δ x + plateau x
  have hf : Continuous f := (continuous_peak δ).add continuous_plateau
  have hf0 : f 0 = 1 := by simp [f, peak, plateau_zero (show (0 : ℝ) ≤ 7 by norm_num)]
  refine ⟨f, hf, fun x => ?_, fun x hx => ?_, ?_⟩
  · exact add_nonneg (le_max_left _ _) (div_nonneg (le_max_left _ _) (by norm_num))
  · rw [hf0]
    by_cases hx' : x ≤ 7
    · dsimp [f]
      rw [plateau_zero hx', add_zero]
      exact max_lt (by norm_num) (sub_lt_self _ (div_pos (abs_pos.mpr hx) hδ))
    · have hp : peak δ x = 0 := peak_zero hδ (by linarith [le_abs_self x])
      dsimp [f]
      rw [hp, zero_add]
      linarith [plateau_le x]
  have hhalf : 2 * δ * B = 1 / 2 := by dsimp [δ]; field_simp <;> ring
  have hconv : ∀ x, mollify φ f x ≤ 1 / 2 := by
    intro x
    by_cases hx : x ≤ 5
    · rw [show mollify φ f x = mollify φ (peak δ) x by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
        dsimp [f]
        rw [plateau_zero (by linarith [hy.1]), add_zero]]
      rw [← hhalf]
      exact peak_mollify_le φ hφ hnonneg hB.le hδ
        (fun y hy => (htmax hy).trans (le_max_right _ _)) x
    · unfold mollify
      have hbound : ∀ y ∈ Icc (-1 : ℝ) 1, φ y * f (x - y) ≤ φ y * (1 / 2) := by
        intro y hy
        dsimp [f]
        rw [peak_zero hδ (by linarith [hy.2, le_abs_self (x - y)]), zero_add]
        exact mul_le_mul_of_nonneg_left (plateau_le _) (hnonneg y)
      calc
        _ ≤ ∫ y in (-1 : ℝ)..1, φ y * (1 / 2 : ℝ) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact (hφ.mul (hf.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
          · exact (hφ.mul continuous_const).intervalIntegrable _ _
          · exact hbound
        _ = 1 / 2 := by rw [intervalIntegral.integral_mul_const, hnorm, one_mul]
  have hconv_eq (x : ℝ) (hx₁ : 10 ≤ x) (hx₂ : x ≤ 11) : mollify φ f x = 1 / 2 := by
    unfold mollify
    calc
      _ = ∫ y in (-1 : ℝ)..1, φ y * (1 / 2 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
        dsimp [f]
        rw [peak_zero hδ (by linarith [hy.2, le_abs_self (x - y)]), zero_add,
          plateau_eq (abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩)]
      _ = 1 / 2 := by rw [intervalIntegral.integral_mul_const, hnorm, one_mul]
  exact ⟨10, 11, by norm_num, fun x => (hconv x).trans_eq (hconv_eq 10 (by norm_num) (by norm_num)).symm,
    fun x => (hconv x).trans_eq (hconv_eq 11 (by norm_num) (by norm_num)).symm⟩
