import OMAStatements.S_mo_186083

open MeasureTheory Set OMA.S_mo_186083

theorem OMA.solution : type_of% @OMA.S_mo_186083.main := by
  intro φ hφ hn _ hmass
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num, by norm_num⟩)
    hφ.continuous.continuousOn
  let C := max 1 (φ m)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let d : ℝ := (8 * C)⁻¹
  have hd : 0 < d := inv_pos.mpr (by positivity)
  have hdC : 8 * C * d = 1 := mul_inv_cancel₀ (by positivity)
  have hd' : d ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (le_max_left 1 (φ m)) hd.le
    dsimp [C] at hdC
    nlinarith
  let spike (x : ℝ) := 2 * max 0 (1 - |x| / d)
  let plateau (x : ℝ) := max 0 (min 1 (|x| - 3))
  let f (x : ℝ) := max (spike x) (plateau x)
  have hfc : Continuous f := by unfold f spike plateau; fun_prop
  have hs0 (x : ℝ) (hx : d ≤ |x|) : spike x = 0 := by
    have := (le_div_iff₀ hd).2 (show 1 * d ≤ |x| by simpa)
    simp [spike, max_eq_left (show 1 - |x| / d ≤ 0 by linarith)]
  have hp0 (x : ℝ) (hx : |x| ≤ 3) : plateau x = 0 := by
    unfold plateau
    exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx))
  have hp1 (x : ℝ) : plateau x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hsp (x : ℝ) : spike x ≤ 2 := by
    have := div_nonneg (abs_nonneg x) hd.le
    unfold spike
    linarith [max_le (show (0 : ℝ) ≤ 1 by norm_num)
      (show 1 - |x| / d ≤ 1 by linarith)]
  have hfn (x : ℝ) : 0 ≤ f x := (le_max_left _ _).trans' (by
    exact mul_nonneg (by norm_num) (le_max_left _ _))
  have hf0 : f 0 = 2 := by simp [f, spike, plateau]
  have hUnique (x : ℝ) (hx : x ≠ 0) : f x < f 0 := by
    rw [hf0]
    have hx' := div_pos (abs_pos.mpr hx) hd
    have hs : spike x < 2 := by
      unfold spike
      linarith [max_lt (show (0 : ℝ) < 1 by norm_num)
        (show 1 - |x| / d < 1 by linarith)]
    exact max_lt hs ((hp1 x).trans_lt (by norm_num))
  have hInt (x : ℝ) : IntervalIntegrable (fun y => φ y * f (x - y)) volume (-1) 1 :=
    (hφ.continuous.mul (hfc.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hflat (x : ℝ) (hx : 5 ≤ |x|) : mollify φ f x = 1 := by
    rw [← hmass]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
    have hy' : |y| ≤ 1 := abs_le.mpr hy
    have hxy : 4 ≤ |x - y| := by
      have := abs_sub_abs_le_abs_sub x y
      linarith
    have hp : plateau (x - y) = 1 := by
      unfold plateau
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    simp [f, hs0 _ (hd'.trans (by linarith)), hp]
  have hbound (x : ℝ) : mollify φ f x ≤ 1 := by
    by_cases hx : 2 ≤ |x|
    · rw [← hmass]
      apply intervalIntegral.integral_mono_on (by norm_num) (hInt x)
        (hφ.continuous.intervalIntegrable _ _)
      intro y hy
      have hy' := abs_le.mpr hy
      have hxy : d ≤ |x - y| := by
        have := abs_sub_abs_le_abs_sub x y
        linarith
      exact mul_le_of_le_one_right (hn y) (max_le (by rw [hs0 _ hxy]; norm_num) (hp1 _))
    · let I := Icc (x - d) (x + d)
      have hle (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
          φ y * f (x - y) ≤ I.indicator (fun _ => 2 * C) y := by
        have hy' := abs_le.mpr hy
        have hp : plateau (x - y) = 0 := hp0 _ (by linarith [abs_sub x y])
        by_cases hmem : y ∈ I
        · rw [indicator_of_mem hmem]
          rw [mul_comm (2 : ℝ) C]
          exact mul_le_mul (le_trans (hmax hy) (le_max_right _ _))
            (max_le (hsp _) (by rw [hp]; norm_num)) (hfn _) hC.le
        · rw [indicator_of_notMem hmem]
          have hh : d ≤ |x - y| := by
            by_contra! hn'
            have hp' := abs_lt.mp hn'
            exact hmem ⟨by linarith, by linarith⟩
          simp [f, hp, hs0 _ hh]
      have hI : MeasurableSet I := measurableSet_Icc
      have hconst : Integrable (I.indicator (fun _ => 2 * C)) volume :=
        (integrableOn_const (by simp [I] : volume I ≠ ⊤)).integrable_indicator hI
      calc
        mollify φ f x ≤ ∫ y in (-1 : ℝ)..1, I.indicator (fun _ => 2 * C) y :=
          intervalIntegral.integral_mono_on (by norm_num) (hInt x) hconst.intervalIntegrable hle
        _ ≤ ∫ y, I.indicator (fun _ => 2 * C) y := by
          rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          exact setIntegral_le_integral hconst (ae_of_all _ (fun y =>
            indicator_nonneg (fun _ _ => by positivity) y))
        _ = 1 / 2 := by
          rw [integral_indicator hI, setIntegral_const]
          change (volume (Icc (x - d) (x + d))).toReal * (2 * C) = _
          rw [Real.volume_Icc]
          rw [ENNReal.toReal_ofReal (show 0 ≤ x + d - (x - d) by linarith)]
          nlinarith
        _ ≤ 1 := by norm_num
  refine ⟨f, hfc, hfn, hUnique, 5, -5, by norm_num, ?_, ?_⟩
  · intro x
    rw [hflat 5 (by norm_num)]
    exact hbound x
  · intro x
    rw [hflat (-5) (by norm_num)]
    exact hbound x
