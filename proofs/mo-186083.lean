import OMAStatements.S_mo_186083
import Mathlib

/-!
# Smooth mollifier counterexample construction for MathOverflow 186083

Given any nonnegative continuous normalized kernel `φ` supported in `[-1, 1]`, we
construct a nonnegative continuous function `f` with a unique strict global maximum at `0`
(`f 0 = 1`) whose mollification `mollify φ f` achieves its global maximum `3/4` at both
`-10` and `10`.
-/

namespace OMA.P186083

open MeasureTheory Set OMA.S_mo_186083

private lemma plat_sum_le (t : ℝ) :
    (3 / 4 : ℝ) * max 0 (min 1 (2 - |t + 10|)) +
      (3 / 4 : ℝ) * max 0 (min 1 (2 - |t - 10|)) ≤ 3 / 4 := by
  have h1 : max (0 : ℝ) (min 1 (2 - |t + 10|)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h2 : max (0 : ℝ) (min 1 (2 - |t - 10|)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  by_cases ht : t ≤ 0
  · have hm : 2 - |t - 10| ≤ 0 := by
      have habs : |t - 10| = -(t - 10) := abs_of_nonpos (by linarith)
      linarith
    have h0 : max (0 : ℝ) (min 1 (2 - |t - 10|)) = 0 :=
      max_eq_left ((min_le_right _ _).trans hm)
    rw [h0, mul_zero, add_zero]
    linarith
  · have hm : 2 - |t + 10| ≤ 0 := by
      have habs : |t + 10| = t + 10 := abs_of_nonneg (by linarith)
      linarith
    have h0 : max (0 : ℝ) (min 1 (2 - |t + 10|)) = 0 :=
      max_eq_left ((min_le_right _ _).trans hm)
    rw [h0, mul_zero, zero_add]
    linarith

/-- Non-vacuous proof relying only on `Continuous φ`. -/
private lemma continuous_mollify_counterexample (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hnonneg : ∀ y, 0 ≤ φ y)
    (hsupp : ∀ y, y ∉ Icc (-1 : ℝ) 1 → φ y = 0)
    (hint1 : (∫ y in (-1 : ℝ)..1, φ y) = 1) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x ≠ 0, f x < f 0) ∧
      ∃ u v : ℝ, u ≠ v ∧ (∀ x, mollify φ f x ≤ mollify φ f u) ∧
        (∀ x, mollify φ f x ≤ mollify φ f v) := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont.continuousOn
  let M : ℝ := max M0 1
  have hM1 : 1 ≤ M := le_max_right M0 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hφM : ∀ y, φ y ≤ M := by
    intro y
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · exact (le_abs_self (φ y)).trans ((hM0 y hy).trans (le_max_left M0 1))
    · rw [hsupp y hy]
      exact hMpos.le
  let η : ℝ := 1 / (8 * M)
  have hη_pos : 0 < η := by positivity
  have hη_lt1 : η < 1 := by
    dsimp [η]
    rw [div_lt_one (by positivity)]
    linarith
  let spike : ℝ → ℝ := fun t => max 0 (1 - |t| / η)
  let platL : ℝ → ℝ := fun t => (3 / 4 : ℝ) * max 0 (min 1 (2 - |t + 10|))
  let platR : ℝ → ℝ := fun t => (3 / 4 : ℝ) * max 0 (min 1 (2 - |t - 10|))
  let f : ℝ → ℝ := fun t => spike t + platL t + platR t
  have hspike_cont : Continuous spike :=
    continuous_const.max (continuous_const.sub (continuous_abs.div_const η))
  have hplatL_cont : Continuous platL :=
    continuous_const.mul
      (continuous_const.max (continuous_const.min (continuous_const.sub (continuous_abs.comp
        (continuous_id.add continuous_const)))))
  have hplatR_cont : Continuous platR :=
    continuous_const.mul
      (continuous_const.max (continuous_const.min (continuous_const.sub (continuous_abs.comp
        (continuous_id.sub continuous_const)))))
  have hf_cont : Continuous f := (hspike_cont.add hplatL_cont).add hplatR_cont
  have hf_nonneg : ∀ x, 0 ≤ f x := by
    intro x
    have hs : 0 ≤ spike x := le_max_left _ _
    have hl : 0 ≤ platL x := mul_nonneg (by norm_num) (le_max_left _ _)
    have hr : 0 ≤ platR x := mul_nonneg (by norm_num) (le_max_left _ _)
    linarith
  have hf0 : f 0 = 1 := by
    have hL0 : platL 0 = 0 := by
      dsimp [platL]
      have : min (1 : ℝ) (2 - |(0 : ℝ) + 10|) ≤ 0 := (min_le_right _ _).trans (by norm_num)
      rw [max_eq_left this, mul_zero]
    have hR0 : platR 0 = 0 := by
      dsimp [platR]
      have : min (1 : ℝ) (2 - |(0 : ℝ) - 10|) ≤ 0 := (min_le_right _ _).trans (by norm_num)
      rw [max_eq_left this, mul_zero]
    have hs0 : spike 0 = 1 := by simp [spike]
    simp [f, hs0, hL0, hR0]
  have hf_lt : ∀ x ≠ 0, f x < f 0 := by
    intro x hx
    rw [hf0]
    by_cases hxt : |x| < η
    · have hx1 : |x| < 1 := lt_trans hxt hη_lt1
      have hL0 : platL x = 0 := by
        dsimp [platL]
        have : min (1 : ℝ) (2 - |x + 10|) ≤ 0 := by
          refine (min_le_right _ _).trans ?_
          have hab : -1 < x ∧ x < 1 := abs_lt.mp hx1
          have : |x + 10| = x + 10 := abs_of_nonneg (by linarith)
          linarith
        rw [max_eq_left this, mul_zero]
      have hR0 : platR x = 0 := by
        dsimp [platR]
        have : min (1 : ℝ) (2 - |x - 10|) ≤ 0 := by
          refine (min_le_right _ _).trans ?_
          have hab : -1 < x ∧ x < 1 := abs_lt.mp hx1
          have : |x - 10| = -(x - 10) := abs_of_nonpos (by linarith)
          linarith
        rw [max_eq_left this, mul_zero]
      have hs_lt : spike x < 1 := by
        dsimp [spike]
        refine max_lt zero_lt_one ?_
        have hxpos : 0 < |x| := abs_pos.mpr hx
        have : 0 < |x| / η := div_pos hxpos hη_pos
        linarith
      simp only [f, hL0, hR0, add_zero]
      exact hs_lt
    · have hxge : η ≤ |x| := le_of_not_gt hxt
      have hs0 : spike x = 0 := by
        dsimp [spike]
        have : 1 ≤ |x| / η := (one_le_div hη_pos).mpr hxge
        exact max_eq_left (by linarith)
      have hsum : platL x + platR x ≤ 3 / 4 := OMA.P186083.plat_sum_le x
      simp only [f, hs0, zero_add]
      linarith
  have hplatL_const : ∀ t ∈ Icc (-11 : ℝ) (-9), f t = 3 / 4 := by
    intro t ht
    have ht1 : -11 ≤ t := ht.1
    have ht2 : t ≤ -9 := ht.2
    have hsp : spike t = 0 := by
      dsimp [spike]
      have : η ≤ |t| := by
        have : |t| = -t := abs_of_nonpos (by linarith)
        linarith [hη_lt1]
      exact max_eq_left (by linarith [(one_le_div hη_pos).mpr this])
    have hR0 : platR t = 0 := by
      dsimp [platR]
      have : |t - 10| = -(t - 10) := abs_of_nonpos (by linarith)
      have hm : min (1 : ℝ) (2 - |t - 10|) ≤ 0 := (min_le_right _ _).trans (by linarith)
      rw [max_eq_left hm, mul_zero]
    have hLval : platL t = 3 / 4 := by
      dsimp [platL]
      have : |t + 10| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hm1 : min (1 : ℝ) (2 - |t + 10|) = 1 := min_eq_left (by linarith)
      rw [hm1, max_eq_right zero_le_one, mul_one]
    simp only [f, hsp, hR0, hLval, zero_add, add_zero]
  have hplatR_const : ∀ t ∈ Icc (9 : ℝ) 11, f t = 3 / 4 := by
    intro t ht
    have ht1 : 9 ≤ t := ht.1
    have ht2 : t ≤ 11 := ht.2
    have hsp : spike t = 0 := by
      dsimp [spike]
      have : η ≤ |t| := by
        have : |t| = t := abs_of_nonneg (by linarith)
        linarith [hη_lt1]
      exact max_eq_left (by linarith [(one_le_div hη_pos).mpr this])
    have hL0 : platL t = 0 := by
      dsimp [platL]
      have : |t + 10| = t + 10 := abs_of_nonneg (by linarith)
      have hm : min (1 : ℝ) (2 - |t + 10|) ≤ 0 := (min_le_right _ _).trans (by linarith)
      rw [max_eq_left hm, mul_zero]
    have hRval : platR t = 3 / 4 := by
      dsimp [platR]
      have : |t - 10| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hm1 : min (1 : ℝ) (2 - |t - 10|) = 1 := min_eq_left (by linarith)
      rw [hm1, max_eq_right zero_le_one, mul_one]
    simp only [f, hsp, hL0, hRval, zero_add, add_zero]
  have hmL : mollify φ f (-10) = 3 / 4 := by
    unfold mollify
    have hcongr : EqOn (fun y => φ y * f (-10 - y)) (fun y => φ y * (3 / 4)) (uIcc (-1 : ℝ) 1) := by
      intro y hy
      rw [uIcc_of_le (by norm_num)] at hy
      dsimp only
      rw [hplatL_const (-10 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const, hint1, one_mul]
  have hmR : mollify φ f 10 = 3 / 4 := by
    unfold mollify
    have hcongr : EqOn (fun y => φ y * f (10 - y)) (fun y => φ y * (3 / 4)) (uIcc (-1 : ℝ) 1) := by
      intro y hy
      rw [uIcc_of_le (by norm_num)] at hy
      dsimp only
      rw [hplatR_const (10 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const, hint1, one_mul]
  have hmax_bd : ∀ x, mollify φ f x ≤ 3 / 4 := by
    intro x
    unfold mollify
    by_cases hx : 2 ≤ |x|
    · have hle : ∀ y ∈ Icc (-1 : ℝ) 1, φ y * f (x - y) ≤ φ y * (3 / 4) := by
        intro y hy
        have hxy1 : 1 ≤ |x - y| := by
          have hyabs : -1 ≤ y ∧ y ≤ 1 := hy
          rcases le_abs.mp hx with hpos | hneg
          · have : x - y ≥ 1 := by linarith
            exact (le_abs_self _).trans' this
          · have : -(x - y) ≥ 1 := by linarith
            exact (neg_le_abs _).trans' this
        have hsp : spike (x - y) = 0 := by
          dsimp [spike]
          have : η ≤ |x - y| := hη_lt1.le.trans hxy1
          exact max_eq_left (by linarith [(one_le_div hη_pos).mpr this])
        have hfxy : f (x - y) ≤ 3 / 4 := by
          simpa [f, hsp] using OMA.P186083.plat_sum_le (x - y)
        exact mul_le_mul_of_nonneg_left hfxy (hnonneg y)
      have hi1 : IntervalIntegrable (fun y => φ y * f (x - y)) volume (-1) 1 :=
        (hφ_cont.mul (hf_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y => φ y * (3 / 4 : ℝ)) volume (-1) 1 :=
        (hφ_cont.mul_const (3 / 4)).intervalIntegrable _ _
      calc ∫ y in (-1 : ℝ)..1, φ y * f (x - y)
          ≤ ∫ y in (-1 : ℝ)..1, φ y * (3 / 4 : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num) hi1 hi2 hle
        _ = 3 / 4 := by rw [intervalIntegral.integral_mul_const, hint1, one_mul]
    · have hxlt : |x| < 2 := lt_of_not_ge hx
      have hxab : -2 < x ∧ x < 2 := abs_lt.mp hxlt
      let g : ℝ → ℝ := (Icc (x - η) (x + η)).indicator (fun _ => M)
      have hg_int : Integrable g :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      have hle : ∀ y ∈ Ioc (-1 : ℝ) 1, φ y * f (x - y) ≤ g y := by
        intro y hy
        have hyab : -1 ≤ y ∧ y ≤ 1 := ⟨hy.1.le, hy.2⟩
        have hL0 : platL (x - y) = 0 := by
          dsimp [platL]
          have : |(x - y) + 10| = (x - y) + 10 := abs_of_nonneg (by linarith)
          have hm : min (1 : ℝ) (2 - |(x - y) + 10|) ≤ 0 := (min_le_right _ _).trans (by linarith)
          rw [max_eq_left hm, mul_zero]
        have hR0 : platR (x - y) = 0 := by
          dsimp [platR]
          have : |(x - y) - 10| = -((x - y) - 10) := abs_of_nonpos (by linarith)
          have hm : min (1 : ℝ) (2 - |(x - y) - 10|) ≤ 0 := (min_le_right _ _).trans (by linarith)
          rw [max_eq_left hm, mul_zero]
        have hfsp : f (x - y) = spike (x - y) := by simp only [f, hL0, hR0, add_zero]
        rw [hfsp]
        by_cases hmem : y ∈ Icc (x - η) (x + η)
        · simp only [g, indicator_of_mem hmem]
          have hsp_le1 : spike (x - y) ≤ 1 := by
            dsimp [spike]
            refine max_le zero_le_one ?_
            have : 0 ≤ |x - y| / η := div_nonneg (abs_nonneg _) hη_pos.le
            linarith
          calc φ y * spike (x - y) ≤ φ y * 1 := mul_le_mul_of_nonneg_left hsp_le1 (hnonneg y)
            _ = φ y := mul_one _
            _ ≤ M := hφM y
        · simp only [g, indicator_of_notMem hmem]
          have hsp0 : spike (x - y) = 0 := by
            dsimp [spike]
            have hge : η < |x - y| := by
              rw [mem_Icc, not_and_or, not_le, not_le] at hmem
              rcases hmem with h | h
              · exact (le_abs_self _).trans_lt' (by linarith)
              · exact (neg_le_abs _).trans_lt' (by linarith)
            exact max_eq_left (by linarith [(one_le_div hη_pos).mpr hge.le])
          rw [hsp0, mul_zero]
      have hint_lhs : IntegrableOn (fun y => φ y * f (x - y)) (Ioc (-1 : ℝ) 1) :=
        ((hφ_cont.mul (hf_cont.comp (continuous_const.sub continuous_id))).continuousOn).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      have hg_eval : ∫ y, g y = 1 / 4 := by
        dsimp [g]
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, Measure.real_def,
          Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        have hMne : M ≠ 0 := hMpos.ne'
        dsimp [η]
        field_simp [hMne]
        ring
      calc ∫ y in (-1 : ℝ)..1, φ y * f (x - y)
          = ∫ y in Ioc (-1 : ℝ) 1, φ y * f (x - y) :=
            intervalIntegral.integral_of_le (by norm_num)
        _ ≤ ∫ y in Ioc (-1 : ℝ) 1, g y :=
            setIntegral_mono_on hint_lhs hg_int.integrableOn measurableSet_Ioc hle
        _ ≤ ∫ y, g y :=
            setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun y =>
              indicator_nonneg (fun _ _ => hMpos.le) y)
        _ = 1 / 4 := hg_eval
        _ ≤ 3 / 4 := by norm_num
  refine ⟨f, hf_cont, hf_nonneg, hf_lt, -10, 10, by norm_num, ?_, ?_⟩
  · intro x; rw [hmL]; exact hmax_bd x
  · intro x; rw [hmR]; exact hmax_bd x

end OMA.P186083

theorem OMA.solution : type_of% @OMA.S_mo_186083.main :=
  fun φ hφ => OMA.P186083.continuous_mollify_counterexample φ hφ.continuous
