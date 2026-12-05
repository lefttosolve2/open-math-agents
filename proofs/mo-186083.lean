import OMAStatements.S_mo_186083

open MeasureTheory Set

namespace OMA.P_mo_186083

open OMA.S_mo_186083

/-- A continuous nonnegative input `f` with a narrow spike of height `1` at `0` (width `δ`)
and two flat plateaus of height `1/2` on `[-10, -6]` and `[6, 10]`.
When `δ` is small relative to `sup_{[-1,1]} φ`, the mollification is `< 1/2` near `0`,
`≤ 1/2` everywhere, and equals `1/2` at both `-8` and `8`. -/
private noncomputable def tent (c w x : ℝ) : ℝ := max 0 (1 - |x - c| / w)

private noncomputable def plateau (a b x : ℝ) : ℝ :=
  if x ≤ a - 1 then 0
  else if x ≤ a then (x - (a - 1)) / 2
  else if x ≤ b then 1 / 2
  else if x ≤ b + 1 then ((b + 1) - x) / 2
  else 0

private lemma continuous_plateau (a b : ℝ) (hab : a ≤ b) : Continuous (plateau a b) := by
  have heq : plateau a b = fun x =>
      min (1 / 2) (max 0 (min ((x - (a - 1)) / 2) (((b + 1) - x) / 2))) := by
    ext x
    unfold plateau
    simp only [min_def, max_def]
    split_ifs <;> linarith
  rw [heq]
  fun_prop

private lemma plateau_nonneg (a b x : ℝ) (hab : a ≤ b) : 0 ≤ plateau a b x := by
  unfold plateau
  split_ifs <;> linarith

private lemma plateau_le_half (a b x : ℝ) (hab : a ≤ b) : plateau a b x ≤ 1 / 2 := by
  unfold plateau
  split_ifs <;> linarith

private lemma plateau_eq_half (a b x : ℝ) (ha : a ≤ x) (hb : x ≤ b) :
    plateau a b x = 1 / 2 := by
  unfold plateau
  split_ifs <;> linarith

private lemma plateau_eq_zero_of_lt (a b x : ℝ) (hx : x ≤ a - 1) : plateau a b x = 0 := by
  unfold plateau
  rw [if_pos hx]

private lemma plateau_eq_zero_of_gt (a b x : ℝ) (hab : a ≤ b) (hx : b + 1 ≤ x) :
    plateau a b x = 0 := by
  unfold plateau
  split_ifs <;> linarith

theorem solution : ∀ (φ : ℝ → ℝ), ContDiff ℝ ⊤ φ → (∀ y, 0 ≤ φ y) →
    (∀ y, y ∉ Icc (-1 : ℝ) 1 → φ y = 0) →
    (∫ y in (-1 : ℝ)..1, φ y) = 1 →
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x ≠ 0, f x < f 0) ∧
      ∃ u v : ℝ, u ≠ v ∧ (∀ x, mollify φ f x ≤ mollify φ f u) ∧
        (∀ x, mollify φ f x ≤ mollify φ f v) := by
  intro φ hφ_smooth hφ_nonneg _hφ_supp hφ_int
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ_cont.continuousOn (s := Icc (-1 : ℝ) 1))
  let M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_le : ∀ y ∈ Icc (-1 : ℝ) 1, φ y ≤ M := by
    intro y hy
    have h1 := hM0 y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg y)] at h1
    exact le_trans h1 (le_max_left _ _)
  let δ : ℝ := min 1 (1 / (8 * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_leM : δ ≤ 1 / (8 * M) := min_le_right _ _
  let f : ℝ → ℝ := fun x => tent 0 δ x + plateau (-10) (-6) x + plateau 6 10 x
  have hf_cont : Continuous f := by
    have htent : Continuous (tent 0 δ) := by unfold tent; fun_prop
    exact (htent.add (continuous_plateau (-10) (-6) (by norm_num))).add
      (continuous_plateau 6 10 (by norm_num))
  have hf_nonneg : ∀ x, 0 ≤ f x := by
    intro x
    dsimp only [f, tent]
    have h1 : 0 ≤ max (0 : ℝ) (1 - |x - 0| / δ) := le_max_left _ _
    have h2 := plateau_nonneg (-10) (-6) x (by norm_num)
    have h3 := plateau_nonneg 6 10 x (by norm_num)
    linarith
  have hf_zero : f 0 = 1 := by
    dsimp only [f, tent]
    rw [sub_self, abs_zero, zero_div, sub_zero, max_eq_right (by norm_num)]
    rw [plateau_eq_zero_of_gt (-10) (-6) 0 (by norm_num) (by norm_num)]
    rw [plateau_eq_zero_of_lt 6 10 0 (by norm_num)]
    ring
  have hf_strict : ∀ x ≠ 0, f x < f 0 := by
    intro x hx
    rw [hf_zero]
    dsimp only [f, tent]
    by_cases hsmall : |x| < δ
    · have hlt : 1 - |x - 0| / δ < 1 := by
        rw [sub_zero]
        have : 0 < |x| / δ := div_pos (abs_pos.mpr hx) hδ_pos
        linarith
      have hmax : max (0 : ℝ) (1 - |x - 0| / δ) < 1 := max_lt zero_lt_one hlt
      have hx_bd : -1 ≤ x ∧ x ≤ 1 := by
        have := abs_le.mp (le_trans hsmall.le hδ_le1)
        exact this
      rw [plateau_eq_zero_of_gt (-10) (-6) x (by norm_num) (by linarith)]
      rw [plateau_eq_zero_of_lt 6 10 x (by linarith)]
      linarith
    · push_neg at hsmall
      have htent0 : max (0 : ℝ) (1 - |x - 0| / δ) = 0 := by
        rw [sub_zero, max_eq_left]
        have : 1 ≤ |x| / δ := (one_le_div hδ_pos).mpr hsmall
        linarith
      rw [htent0, zero_add]
      by_cases hx0 : x ≤ 0
      · rw [plateau_eq_zero_of_lt 6 10 x (by linarith), add_zero]
        linarith [plateau_le_half (-10) (-6) x (by norm_num)]
      · rw [plateau_eq_zero_of_gt (-10) (-6) x (by norm_num) (by linarith), zero_add]
        linarith [plateau_le_half 6 10 x (by norm_num)]
  have hmoll_neg8 : mollify φ f (-8) = 1 / 2 := by
    unfold mollify
    have hcongr : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, φ y * f (-8 - y) = φ y * (1 / 2) := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
      congr 1
      dsimp only [f, tent]
      have htent0 : max (0 : ℝ) (1 - |-8 - y - 0| / δ) = 0 := by
        rw [max_eq_left]
        have habs : 7 ≤ |-8 - y - 0| := by
          rw [abs_of_neg (by linarith [hy.1, hy.2])]; linarith [hy.1, hy.2]
        have : 1 ≤ |-8 - y - 0| / δ := (one_le_div hδ_pos).mpr (by linarith)
        linarith
      rw [htent0, zero_add]
      rw [plateau_eq_half (-10) (-6) (-8 - y) (by linarith [hy.2]) (by linarith [hy.1])]
      rw [plateau_eq_zero_of_lt 6 10 (-8 - y) (by linarith [hy.1])]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const, hφ_int, one_mul]
  have hmoll_pos8 : mollify φ f 8 = 1 / 2 := by
    unfold mollify
    have hcongr : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, φ y * f (8 - y) = φ y * (1 / 2) := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
      congr 1
      dsimp only [f, tent]
      have htent0 : max (0 : ℝ) (1 - |8 - y - 0| / δ) = 0 := by
        rw [max_eq_left]
        have habs : 7 ≤ |8 - y - 0| := by
          rw [abs_of_pos (by linarith [hy.1, hy.2])]; linarith [hy.1, hy.2]
        have : 1 ≤ |8 - y - 0| / δ := (one_le_div hδ_pos).mpr (by linarith)
        linarith
      rw [htent0, zero_add]
      rw [plateau_eq_zero_of_gt (-10) (-6) (8 - y) (by norm_num) (by linarith [hy.2])]
      rw [plateau_eq_half 6 10 (8 - y) (by linarith [hy.2]) (by linarith [hy.1])]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const, hφ_int, one_mul]
  have hmoll_le : ∀ x : ℝ, mollify φ f x ≤ 1 / 2 := by
    intro x
    unfold mollify
    by_cases hmid : |x| ≤ 2
    · -- Near `0`, `x - y ∈ [-3, 3]` so both plateaus vanish and only the narrow tent contributes.
      have hpt : ∀ y ∈ Icc (-1 : ℝ) 1,
          φ y * f (x - y) ≤ M * (Set.Icc (x - δ) (x + δ)).indicator (fun _ => (1 : ℝ)) y := by
        intro y hy
        have hxbd := abs_le.mp hmid
        have hfx : f (x - y) = tent 0 δ (x - y) := by
          dsimp only [f]
          rw [plateau_eq_zero_of_gt (-10) (-6) (x - y) (by norm_num) (by linarith [hy.1, hy.2])]
          rw [plateau_eq_zero_of_lt 6 10 (x - y) (by linarith [hy.1, hy.2])]
          ring
        rw [hfx]
        by_cases hxy : y ∈ Set.Icc (x - δ) (x + δ)
        · rw [Set.indicator_of_mem hxy]
          have htle : tent 0 δ (x - y) ≤ 1 := by
            unfold tent
            refine max_le zero_le_one ?_
            have : 0 ≤ |x - y - 0| / δ := div_nonneg (abs_nonneg _) hδ_pos.le
            linarith
          have ht0 : 0 ≤ tent 0 δ (x - y) := le_max_left _ _
          calc φ y * tent 0 δ (x - y) ≤ M * tent 0 δ (x - y) :=
                mul_le_mul_of_nonneg_right (hφ_le y hy) ht0
            _ ≤ M * 1 := mul_le_mul_of_nonneg_left htle hM_pos.le
        · rw [Set.indicator_of_notMem hxy, mul_zero]
          have hge : δ ≤ |x - y| := by
            by_contra hlt
            push_neg at hlt
            have hab := abs_le.mp hlt.le
            exact hxy ⟨by linarith, by linarith⟩
          have ht0 : tent 0 δ (x - y) = 0 := by
            unfold tent
            rw [sub_zero, max_eq_left]
            have : 1 ≤ |x - y| / δ := (one_le_div hδ_pos).mpr hge
            linarith
          rw [ht0, mul_zero]
      have h1 : (∫ y in (-1 : ℝ)..1, φ y * f (x - y)) ≤
          ∫ y in (-1 : ℝ)..1, M * (Set.Icc (x - δ) (x + δ)).indicator (fun _ => (1 : ℝ)) y := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ hpt
        · exact (hφ_cont.mul (hf_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
        · have hint : Integrable (fun y : ℝ => (Set.Icc (x - δ) (x + δ)).indicator (fun _ => (1 : ℝ)) y)
              volume :=
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
              measurableSet_Icc
          exact (hint.const_mul M).intervalIntegrable
      have h2 : (∫ y in (-1 : ℝ)..1, M * (Set.Icc (x - δ) (x + δ)).indicator (fun _ => (1 : ℝ)) y) ≤
          M * (2 * δ) := by
        rw [intervalIntegral.integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        calc ∫ y in Ioc (-1 : ℝ) 1, (Icc (x - δ) (x + δ)).indicator (fun _ => (1 : ℝ)) y
            ≤ ∫ y : ℝ, (Icc (x - δ) (x + δ)).indicator (fun _ => (1 : ℝ)) y := by
              refine setIntegral_le_integral ?_ (ae_of_all _ fun y => ?_)
              · exact (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
                  measurableSet_Icc
              · exact Set.indicator_nonneg (fun _ _ => zero_le_one) y
          _ = (volume (Icc (x - δ) (x + δ))).toReal := by
              rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
                Measure.real_def]
          _ = 2 * δ := by
              rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
              ring
      have h3 : M * (2 * δ) ≤ 1 / 4 := by
        calc M * (2 * δ) ≤ M * (2 * (1 / (8 * M))) := by
              refine mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
          _ = 1 / 4 := by field_simp [hM_pos.ne']; ring
      linarith
    · -- Away from `0` (`|x| > 2`), `|x - y| ≥ 1 ≥ δ` on `[-1, 1]`, so `f(x - y) ≤ 1/2`.
      push_neg at hmid
      have hpt : ∀ y ∈ Icc (-1 : ℝ) 1, φ y * f (x - y) ≤ φ y * (1 / 2) := by
        intro y hy
        refine mul_le_mul_of_nonneg_left ?_ (hφ_nonneg y)
        have habs : 1 ≤ |x - y| := by
          rcases lt_or_gt_of_ne (show x ≠ 0 by intro h0; rw [h0, abs_zero] at hmid; linarith) with hneg | hpos
          · rw [abs_of_neg hneg] at hmid
            rw [abs_of_neg (by linarith [hy.1, hy.2])]; linarith [hy.1, hy.2]
          · rw [abs_of_pos hpos] at hmid
            rw [abs_of_pos (by linarith [hy.1, hy.2])]; linarith [hy.1, hy.2]
        dsimp only [f]
        have htent0 : tent 0 δ (x - y) = 0 := by
          unfold tent
          rw [sub_zero, max_eq_left]
          have : 1 ≤ |x - y| / δ := (one_le_div hδ_pos).mpr (by linarith)
          linarith
        rw [htent0, zero_add]
        by_cases hxy0 : x - y ≤ 0
        · rw [plateau_eq_zero_of_lt 6 10 (x - y) (by linarith), add_zero]
          exact plateau_le_half (-10) (-6) (x - y) (by norm_num)
        · rw [plateau_eq_zero_of_gt (-10) (-6) (x - y) (by norm_num) (by linarith), zero_add]
          exact plateau_le_half 6 10 (x - y) (by norm_num)
      have h1 : (∫ y in (-1 : ℝ)..1, φ y * f (x - y)) ≤ ∫ y in (-1 : ℝ)..1, φ y * (1 / 2) :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((hφ_cont.mul (hf_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _)
          ((hφ_cont.mul continuous_const).intervalIntegrable _ _) hpt
      rw [intervalIntegral.integral_mul_const, hφ_int, one_mul] at h1
      exact h1
  refine ⟨f, hf_cont, hf_nonneg, hf_strict, -8, 8, by norm_num, ?_, ?_⟩
  · intro x; rw [hmoll_neg8]; exact hmoll_le x
  · intro x; rw [hmoll_pos8]; exact hmoll_le x

end OMA.P_mo_186083

theorem OMA.solution : type_of% @OMA.S_mo_186083.main :=
  OMA.P_mo_186083.solution
