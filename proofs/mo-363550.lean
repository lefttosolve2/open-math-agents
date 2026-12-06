import OMAStatements.S_mo_363550

-- Credit: @andreafulcheri

open MeasureTheory Filter Topology Real
open scoped BigOperators ENNReal NNReal

namespace OMA.S_mo_363550.Proof

section Poisson

lemma integral_sin_pow_half_pi (n : ℕ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ n) =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ n := by
  have hcont : Continuous (fun θ : ℝ => Real.sin θ ^ n) := Real.continuous_sin.pow n
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (Real.pi / 2))
    (hcont.intervalIntegrable (Real.pi / 2) Real.pi)
  have h2 : (∫ θ in (Real.pi / 2)..Real.pi, Real.sin θ ^ n) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ n := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ => Real.sin θ ^ n) Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
    simp only [sub_zero, Real.sin_pi_sub] at hsub
    have hpi : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [hpi] at hsub
    exact hsub.symm
  linarith

lemma prod_odd_div_even_factorial (k : ℕ) :
    (∏ i ∈ Finset.range (k + 1), (2 * (i : ℝ) + 1) / (2 * i + 2)) /
      ((2 * k + 1).factorial : ℝ) =
      (1 / 2 : ℝ) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
  induction k with
  | zero => norm_num [Finset.prod_range_one, Nat.factorial]
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
        ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2)) * ((2 * k + 1).factorial : ℝ) := by
      have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
      push_cast
      ring
    have hk1 : (((k + 1).factorial : ℝ)) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk2 : (((k + 2).factorial : ℝ)) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hp : (∏ i ∈ Finset.range (k + 1), (2 * (i : ℝ) + 1) / (2 * i + 2)) =
        ((1 / 2 : ℝ) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) *
          ((2 * k + 1).factorial : ℝ) := by
      have hne : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
      exact (div_eq_iff hne).mp ih
    rw [hfac, hk1, hk2, hp]
    have hne1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have hne2 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hne3 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hne4 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    have hne5 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have hne6 : (2 * ((k + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
    have hne7 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hne8 : ((k : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    rw [pow_add]
    field_simp
    ring

lemma bessel_coeff_eq (k : ℕ) :
    ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * k + 2)) /
      ((2 * k + 1).factorial : ℝ) =
      (1 / 2 : ℝ) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
  have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
  rw [h2, integral_sin_pow_half_pi, integral_sin_pow_even]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsimp : (2 / Real.pi) * ((1 / 2 : ℝ) *
      (Real.pi * ∏ i ∈ Finset.range (k + 1), (2 * (i : ℝ) + 1) / (2 * i + 2))) =
      ∏ i ∈ Finset.range (k + 1), (2 * (i : ℝ) + 1) / (2 * i + 2) := by
    field_simp
  rw [hsimp]
  exact prod_odd_div_even_factorial k

theorem besselJ1_eq_poisson (u : ℝ) :
    besselJ1 u =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * Real.sin (u * Real.sin θ) := by
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  rw [intervalIntegral.integral_of_le hle]
  let F : ℕ → ℝ → ℝ := fun k θ =>
    (-1 : ℝ) ^ k * u ^ (2 * k + 1) * Real.sin θ ^ (2 * k + 2) / ((2 * k + 1).factorial : ℝ)
  have hsum_pt : ∀ θ : ℝ, Real.sin θ * Real.sin (u * Real.sin θ) = ∑' k : ℕ, F k θ := by
    intro θ
    have hs := (Real.hasSum_sin (u * Real.sin θ)).mul_left (Real.sin θ)
    rw [← hs.tsum_eq]
    refine tsum_congr fun k => ?_
    dsimp only [F]
    rw [mul_pow, pow_succ (Real.sin θ) (2 * k + 1)]
    ring
  simp_rw [hsum_pt]
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Set.Ioc 0 (Real.pi / 2)) := by
    intro k
    refine Continuous.integrableOn_Ioc ?_
    exact (((continuous_const.mul (Real.continuous_sin.pow _))).div_const _)
  have hF_norm : ∀ k : ℕ,
      ∫ θ in Set.Ioc (0 : ℝ) (Real.pi / 2), ‖F k θ‖ ≤
        (Real.pi / 2) * (|u| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
    intro k
    have hbound : ∀ θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
        ‖F k θ‖ ≤ |u| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
      intro θ _
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_pow, abs_pow, Nat.abs_cast]
      have hsin : |Real.sin θ| ^ (2 * k + 2) ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc |u| ^ (2 * k + 1) * |Real.sin θ| ^ (2 * k + 2)
          ≤ |u| ^ (2 * k + 1) * 1 := mul_le_mul_of_nonneg_left hsin (by positivity)
        _ = |u| ^ (2 * k + 1) := mul_one _
    calc ∫ θ in Set.Ioc (0 : ℝ) (Real.pi / 2), ‖F k θ‖
        ≤ ∫ _ in Set.Ioc (0 : ℝ) (Real.pi / 2),
            |u| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
          refine setIntegral_mono_on (hF_int k).norm (integrableOn_const (by simp))
            measurableSet_Ioc hbound
      _ = (Real.pi / 2) * (|u| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hle, smul_eq_mul]
  have hsum_norm : Summable (fun k : ℕ => ∫ θ in Set.Ioc (0 : ℝ) (Real.pi / 2), ‖F k θ‖) := by
    refine Summable.of_nonneg_of_le
      (fun k => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
      hF_norm ?_
    exact (Real.hasSum_sinh |u|).summable.mul_left (Real.pi / 2)
  rw [← integral_tsum_of_summable_integral_norm hF_int hsum_norm]
  have hterm : ∀ k : ℕ,
      (2 / Real.pi) * ∫ θ in Set.Ioc (0 : ℝ) (Real.pi / 2), F k θ =
        (-1 : ℝ) ^ k * (u / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
    intro k
    have hsplit : (∫ θ in Set.Ioc (0 : ℝ) (Real.pi / 2), F k θ) =
        ((-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
          ∫ θ in Set.Ioc (0 : ℝ) (Real.pi / 2), Real.sin θ ^ (2 * k + 2) := by
      have hFeq : (fun θ => F k θ) = fun θ =>
          ((-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
            Real.sin θ ^ (2 * k + 2) := by
        ext θ; dsimp only [F]; ring
      rw [hFeq, integral_const_mul]
    rw [hsplit, ← intervalIntegral.integral_of_le hle]
    have hc := bessel_coeff_eq k
    calc (2 / Real.pi) * (((-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
            ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * k + 2))
        = (-1 : ℝ) ^ k * u ^ (2 * k + 1) *
            (((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * k + 2)) /
              ((2 * k + 1).factorial : ℝ)) := by ring
      _ = (-1 : ℝ) ^ k * u ^ (2 * k + 1) *
            ((1 / 2 : ℝ) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) := by
            rw [hc]
      _ = (-1 : ℝ) ^ k * (u / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
            simp_rw [div_pow, one_pow]
            ring
  rw [← tsum_mul_left]
  simp_rw [hterm]
  rfl

end Poisson

section Decay

lemma abs_besselJ1_le_one (u : ℝ) : |besselJ1 u| ≤ 1 := by
  rw [besselJ1_eq_poisson, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hint : ‖∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * Real.sin (u * Real.sin θ)‖ ≤
      1 * |Real.pi / 2 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hle, one_mul] at hint
  calc (2 / Real.pi) * |∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * Real.sin (u * Real.sin θ)|
      ≤ (2 / Real.pi) * (Real.pi / 2) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 1 := by field_simp

lemma abs_besselJ1_le_abs (u : ℝ) : |besselJ1 u| ≤ |u| := by
  rw [besselJ1_eq_poisson, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hint : ‖∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * Real.sin (u * Real.sin θ)‖ ≤
      |u| * |Real.pi / 2 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |Real.sin (u * Real.sin θ)| ≤ |u * Real.sin θ| := Real.abs_sin_le_abs
    have h2 : |u * Real.sin θ| ≤ |u| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg u) (Real.abs_sin_le_one θ)
    calc |Real.sin θ| * |Real.sin (u * Real.sin θ)|
        ≤ 1 * |u| := mul_le_mul (Real.abs_sin_le_one _) (h1.trans h2) (abs_nonneg _) zero_le_one
      _ = |u| := one_mul _
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hle] at hint
  calc (2 / Real.pi) * |∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * Real.sin (u * Real.sin θ)|
      ≤ (2 / Real.pi) * (|u| * (Real.pi / 2)) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = |u| := by field_simp

lemma continuous_besselJ1 : Continuous besselJ1 := by
  have heq : besselJ1 = fun u => (2 / Real.pi) *
      ∫ θ in Set.Ioc (0 : ℝ) (Real.pi / 2), Real.sin θ * Real.sin (u * Real.sin θ) := by
    ext u
    rw [besselJ1_eq_poisson, intervalIntegral.integral_of_le (by positivity)]
  rw [heq]
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro u
    exact (Real.continuous_sin.mul (Real.continuous_sin.comp (continuous_const.mul Real.continuous_sin))).aestronglyMeasurable
  · intro u
    filter_upwards with θ
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  · exact integrableOn_const (by simp)
  · filter_upwards with θ
    fun_prop

lemma abs_besselJ1_le_three_div_sqrt {u : ℝ} (hu : 1 ≤ u) :
    |besselJ1 u| ≤ 3 / Real.sqrt u := by
  have hu_pos : 0 < u := by linarith
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hsqrt_ge : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr hu
  have hinv_le : 1 / Real.sqrt u ≤ 1 := div_le_one_of_le₀ hsqrt_ge (by positivity)
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  set a : ℝ := Real.pi / 2 - 1 / Real.sqrt u
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have ha_lt : a < Real.pi / 2 := by dsimp [a]; linarith [div_pos one_pos hsqrt_pos]
  have hcont : Continuous (fun θ : ℝ => Real.sin θ * Real.sin (u * Real.sin θ)) :=
    Real.continuous_sin.mul (Real.continuous_sin.comp (continuous_const.mul Real.continuous_sin))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a (Real.pi / 2))
  have htail : |∫ θ in a..(Real.pi / 2), Real.sin θ * Real.sin (u * Real.sin θ)| ≤
      1 / Real.sqrt u := by
    have hn : ‖∫ θ in a..(Real.pi / 2), Real.sin θ * Real.sin (u * Real.sin θ)‖ ≤
        1 * |Real.pi / 2 - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
    rw [Real.norm_eq_abs, one_mul, abs_of_pos (sub_pos.mpr ha_lt)] at hn
    have hdiff : Real.pi / 2 - a = 1 / Real.sqrt u := by dsimp [a]; ring
    rwa [hdiff] at hn
  let F : ℝ → ℝ := fun θ => -Real.tan θ / u
  let F' : ℝ → ℝ := fun θ => -(1 / Real.cos θ ^ 2) / u
  let G : ℝ → ℝ := fun θ => Real.cos (u * Real.sin θ)
  let G' : ℝ → ℝ := fun θ => -Real.sin (u * Real.sin θ) * (u * Real.cos θ)
  have hcos_pos : ∀ θ ∈ Set.uIcc 0 a, 0 < Real.cos θ := by
    intro θ hθ
    rw [Set.uIcc_of_le ha_pos.le] at hθ
    refine Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], ?_⟩
    exact lt_of_le_of_lt hθ.2 ha_lt
  have hF_deriv : ∀ θ ∈ Set.uIcc 0 a, HasDerivAt F (F' θ) θ := by
    intro θ hθ
    have hne : Real.cos θ ≠ 0 := (hcos_pos θ hθ).ne'
    exact ((Real.hasDerivAt_tan hne).neg).div_const u
  have hG_deriv : ∀ θ ∈ Set.uIcc 0 a, HasDerivAt G (G' θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t => u * Real.sin t) (u * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul u
    exact (Real.hasDerivAt_cos (u * Real.sin θ)).comp θ h1
  have hF'_cont : ContinuousOn F' (Set.uIcc 0 a) := by
    intro θ hθ
    refine ContinuousAt.continuousWithinAt ?_
    have hne : Real.cos θ ≠ 0 := (hcos_pos θ hθ).ne'
    exact ((continuousAt_const.div (Real.continuous_cos.continuousAt.pow 2) (pow_ne_zero 2 hne)).neg).div_const u
  have hG'_cont : ContinuousOn G' (Set.uIcc 0 a) :=
    Continuous.continuousOn (by fun_prop)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hF_deriv hG_deriv (hF'_cont.intervalIntegrable) (hG'_cont.intervalIntegrable)
  have heq_int : (∫ θ in (0 : ℝ)..a, Real.sin θ * Real.sin (u * Real.sin θ)) =
      ∫ θ in (0 : ℝ)..a, F θ * G' θ := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    have hne : Real.cos θ ≠ 0 := (hcos_pos θ hθ).ne'
    dsimp only [F, G']
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hcos_a_pos : 0 < Real.cos a := hcos_pos a (Set.right_mem_uIcc)
  have hcos_a_ge : (2 / Real.pi) * (1 / Real.sqrt u) ≤ Real.cos a := by
    have hsin : Real.cos a = Real.sin (1 / Real.sqrt u) := by
      dsimp [a]
      rw [Real.cos_pi_div_two_sub]
    rw [hsin]
    refine Real.mul_le_sin (by positivity) ?_
    linarith
  have hinv_cosa : 1 / (u * Real.cos a) ≤ (Real.pi / 2) / Real.sqrt u := by
    have h1 : (2 / Real.pi) * Real.sqrt u ≤ u * Real.cos a := by
      calc (2 / Real.pi) * Real.sqrt u
          = u * ((2 / Real.pi) * (1 / Real.sqrt u)) := by
            have : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
            field_simp; rw [this]
        _ ≤ u * Real.cos a := mul_le_mul_of_nonneg_left hcos_a_ge hu_pos.le
    calc 1 / (u * Real.cos a)
        ≤ 1 / ((2 / Real.pi) * Real.sqrt u) :=
          one_div_le_one_div_of_le (by positivity) h1
      _ = (Real.pi / 2) / Real.sqrt u := by field_simp
  have hbdry : |F a * G a - F 0 * G 0| ≤ 1 / (u * Real.cos a) := by
    have hF0 : F 0 = 0 := by dsimp [F]; simp
    rw [hF0, zero_mul, sub_zero, abs_mul]
    have hFa : |F a| ≤ 1 / (u * Real.cos a) := by
      dsimp [F]
      rw [abs_div, abs_neg, Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hu_pos,
        abs_of_pos hcos_a_pos, div_div, mul_comm (Real.cos a) u]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one a) (by positivity)
    have hGa : |G a| ≤ 1 := Real.abs_cos_le_one _
    calc |F a| * |G a| ≤ (1 / (u * Real.cos a)) * 1 :=
          mul_le_mul hFa hGa (abs_nonneg _) (by positivity)
      _ = 1 / (u * Real.cos a) := mul_one _
  have hint_F'G : |∫ θ in (0 : ℝ)..a, F' θ * G θ| ≤ 1 / (u * Real.cos a) := by
    have hmono : |∫ θ in (0 : ℝ)..a, F' θ * G θ| ≤
        ∫ θ in (0 : ℝ)..a, (1 / u) * (1 / Real.cos θ ^ 2) := by
      have h1 : ‖∫ θ in (0 : ℝ)..a, F' θ * G θ‖ ≤
          ∫ θ in (0 : ℝ)..a, ‖F' θ * G θ‖ :=
        intervalIntegral.norm_integral_le_integral_norm ha_pos.le
      rw [Real.norm_eq_abs] at h1
      refine h1.trans ?_
      refine intervalIntegral.integral_mono_on ha_pos.le ?_ ?_ ?_
      · exact ((hF'_cont.mul (Continuous.continuousOn (by fun_prop))).norm).intervalIntegrable
      · refine ContinuousOn.intervalIntegrable ?_
        intro θ hθ
        refine ContinuousAt.continuousWithinAt ?_
        have hne : Real.cos θ ≠ 0 := (hcos_pos θ hθ).ne'
        exact continuousAt_const.mul (continuousAt_const.div (Real.continuous_cos.continuousAt.pow 2) (pow_ne_zero 2 hne))
      · intro θ hθ
        rw [Real.norm_eq_abs, abs_mul]
        have hcos2 : 0 < Real.cos θ ^ 2 := sq_pos_of_pos (hcos_pos θ (Set.uIcc_of_le ha_pos.le ▸ hθ))
        have hF'a : |F' θ| = (1 / u) * (1 / Real.cos θ ^ 2) := by
          dsimp [F']
          rw [abs_div, abs_neg, abs_of_pos hu_pos, abs_of_pos (one_div_pos.mpr hcos2)]
          ring
        rw [hF'a]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have heval : (∫ θ in (0 : ℝ)..a, (1 / u) * (1 / Real.cos θ ^ 2)) = Real.tan a / u := by
      rw [intervalIntegral.integral_const_mul]
      have hderiv : ∀ θ ∈ Set.uIcc 0 a, HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ := by
        intro θ hθ
        exact Real.hasDerivAt_tan (hcos_pos θ hθ).ne'
      have hcont_sec : ContinuousOn (fun θ => 1 / Real.cos θ ^ 2) (Set.uIcc 0 a) := by
        intro θ hθ
        refine ContinuousAt.continuousWithinAt ?_
        exact continuousAt_const.div (Real.continuous_cos.continuousAt.pow 2)
          (pow_ne_zero 2 (hcos_pos θ hθ).ne')
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_sec.intervalIntegrable,
        Real.tan_zero, sub_zero]
      ring
    have htan : Real.tan a / u ≤ 1 / (u * Real.cos a) := by
      rw [Real.tan_eq_sin_div_cos, div_div, mul_comm (Real.cos a) u]
      have hsin_le : Real.sin a ≤ 1 := Real.sin_le_one a
      exact div_le_div_of_nonneg_right hsin_le (by positivity)
    exact hmono.trans (heval.le.trans htan)
  have hmain_int : |∫ θ in (0 : ℝ)..a, Real.sin θ * Real.sin (u * Real.sin θ)| ≤
      Real.pi / Real.sqrt u := by
    rw [heq_int, hibp]
    calc |F a * G a - F 0 * G 0 - ∫ θ in (0 : ℝ)..a, F' θ * G θ|
        ≤ |F a * G a - F 0 * G 0| + |∫ θ in (0 : ℝ)..a, F' θ * G θ| := abs_sub _ _
      _ ≤ 1 / (u * Real.cos a) + 1 / (u * Real.cos a) := add_le_add hbdry hint_F'G
      _ ≤ (Real.pi / 2) / Real.sqrt u + (Real.pi / 2) / Real.sqrt u := add_le_add hinv_cosa hinv_cosa
      _ = Real.pi / Real.sqrt u := by ring
  rw [besselJ1_eq_poisson, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
  have htot : |∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * Real.sin (u * Real.sin θ)| ≤
      (Real.pi + 1) / Real.sqrt u := by
    rw [← hsplit]
    calc |(∫ θ in (0 : ℝ)..a, Real.sin θ * Real.sin (u * Real.sin θ)) +
            ∫ θ in a..(Real.pi / 2), Real.sin θ * Real.sin (u * Real.sin θ)|
        ≤ |∫ θ in (0 : ℝ)..a, Real.sin θ * Real.sin (u * Real.sin θ)| +
            |∫ θ in a..(Real.pi / 2), Real.sin θ * Real.sin (u * Real.sin θ)| := abs_add_le _ _
      _ ≤ Real.pi / Real.sqrt u + 1 / Real.sqrt u := add_le_add hmain_int htail
      _ = (Real.pi + 1) / Real.sqrt u := by ring
  calc (2 / Real.pi) * |∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * Real.sin (u * Real.sin θ)|
      ≤ (2 / Real.pi) * ((Real.pi + 1) / Real.sqrt u) := mul_le_mul_of_nonneg_left htot (by positivity)
    _ = (2 + 2 / Real.pi) / Real.sqrt u := by field_simp
    _ ≤ 3 / Real.sqrt u := by
        refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
        have h2pi : 2 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
        linarith

end Decay

section Schur

lemma measurable_abs_besselJ1_div : Measurable (fun u : ℝ => |besselJ1 u| / u) :=
  continuous_besselJ1.abs.measurable.div measurable_id

lemma integrableOn_abs_besselJ1_div :
    IntegrableOn (fun u : ℝ => |besselJ1 u| / u) (Set.Ioi (0 : ℝ)) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 1) :=
      continuous_const.integrableOn_Ioc
    refine Integrable.mono' hconst
      measurable_abs_besselJ1_div.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos hu.1]
    have h1 : |besselJ1 u| ≤ u := (abs_besselJ1_le_abs u).trans_eq (abs_of_pos hu.1)
    exact (div_le_one hu.1).mpr h1
  · have hrpow : IntegrableOn (fun u : ℝ => 3 * u ^ (-(3 : ℝ) / 2)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) / 2 < -1) zero_lt_one).const_mul 3
    refine Integrable.mono' hrpow measurable_abs_besselJ1_div.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_ge : 1 ≤ u := le_of_lt hu
    have hu_pos : 0 < u := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos hu_pos]
    have h1 : |besselJ1 u| / u ≤ (3 / Real.sqrt u) / u :=
      div_le_div_of_nonneg_right (abs_besselJ1_le_three_div_sqrt hu_ge) hu_pos.le
    refine h1.trans_eq ?_
    rw [div_div, mul_comm (Real.sqrt u) u, Real.sqrt_eq_rpow]
    have hr : u * u ^ ((1 : ℝ) / 2) = u ^ ((3 : ℝ) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu_pos]
      norm_num
    rw [hr, div_eq_mul_inv, ← Real.rpow_neg hu_pos.le]
    ring_nf

noncomputable def C_bessel : ℝ := ∫ u in Set.Ioi (0 : ℝ), |besselJ1 u| / u

lemma C_bessel_nonneg : 0 ≤ C_bessel :=
  setIntegral_nonneg measurableSet_Ioi fun _ hu => div_nonneg (abs_nonneg _) hu.le

noncomputable def M_bessel : ℝ := 2 * C_bessel

lemma M_bessel_nonneg : 0 ≤ M_bessel := mul_nonneg (by norm_num) C_bessel_nonneg

lemma besselKernel_symm (x y : ℝ) : besselKernel x y = besselKernel y x := by
  simp only [besselKernel, mul_comm x y]

lemma measurable_besselKernel : Measurable (fun p : ℝ × ℝ => besselKernel p.1 p.2) := by
  have hm : Measurable (fun p : ℝ × ℝ => p.1 * p.2) := measurable_fst.mul measurable_snd
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurableSet_eq_fun hm measurable_const
  · exact (continuous_besselJ1.measurable.comp (measurable_const.mul (hm.sqrt))).div hm.sqrt

lemma lintegral_besselKernel_div_sqrt {x : ℝ} (hx : 0 < x) :
    (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (|besselKernel x y| / Real.sqrt y)) =
      ENNReal.ofReal (M_bessel / Real.sqrt x) := by
  let g : ℝ → ℝ := fun u => u ^ 2 / (4 * x)
  let g' : ℝ → ℝ := fun u => u / (2 * x)
  have hg_img : g '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi, g]
    constructor
    · rintro ⟨u, hu, rfl⟩
      positivity
    · intro hy
      refine ⟨2 * Real.sqrt (x * y), by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
      ring
  have hg_inj : Set.InjOn g (Set.Ioi (0 : ℝ)) := by
    intro u hu v hv huv
    dsimp only [g] at huv
    have huv2 : u ^ 2 = v ^ 2 := by
      have h4x : (4 * x : ℝ) ≠ 0 := by positivity
      exact (div_left_inj' h4x).mp huv
    have hu_pos : 0 < u := hu
    have hv_pos : 0 < v := hv
    have hmul : (u - v) * (u + v) = 0 := by
      calc (u - v) * (u + v) = u ^ 2 - v ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr huv2
    rcases mul_eq_zero.mp hmul with h | h <;> linarith
  have hg_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g (g' u) (Set.Ioi (0 : ℝ)) u := by
    intro u _
    have h1 : HasDerivAt g (↑(2 : ℕ) * u ^ (2 - 1) / (4 * x)) u :=
      (hasDerivAt_pow 2 u).div_const (4 * x)
    have h2 : (↑(2 : ℕ) * u ^ (2 - 1) / (4 * x)) = u / (2 * x) := by
      norm_num
      ring
    exact (h1.congr_deriv h2).hasDerivWithinAt
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hg_deriv hg_inj
    (fun y => ENNReal.ofReal (|besselKernel x y| / Real.sqrt y))
  rw [hg_img] at hcov
  rw [hcov]
  have hcongr : (∫⁻ u in Set.Ioi (0 : ℝ),
      ENNReal.ofReal |g' u| * ENNReal.ofReal (|besselKernel x (g u)| / Real.sqrt (g u))) =
      ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 / Real.sqrt x) * ENNReal.ofReal (|besselJ1 u| / u) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := hu
    have hsqrt_x : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hgu_pos : 0 < g u := by dsimp [g]; positivity
    have hxgu_ne : x * g u ≠ 0 := by positivity
    have hsqrt_xgu : Real.sqrt (x * g u) = u / 2 := by
      dsimp [g]
      have hsq : x * (u ^ 2 / (4 * x)) = (u / 2) ^ 2 := by field_simp; ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hsqrt_gu : Real.sqrt (g u) = u / (2 * Real.sqrt x) := by
      dsimp [g]
      have hsq : u ^ 2 / (4 * x) = (u / (2 * Real.sqrt x)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hx.le]
        ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hb : besselKernel x (g u) = besselJ1 u / (u / 2) := by
      rw [besselKernel, if_neg hxgu_ne, hsqrt_xgu]
      ring_nf
    have hg'_abs : |g' u| = u / (2 * x) := abs_of_pos (by dsimp [g']; positivity)
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hg'_abs, hb, hsqrt_gu, abs_div, abs_of_pos (by positivity : 0 < u / 2)]
    have hxx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    field_simp
    rw [hxx]
    ring
  rw [hcongr, lintegral_const_mul _ measurable_abs_besselJ1_div.ennreal_ofReal]
  have hint_eq : (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (|besselJ1 u| / u)) =
      ENNReal.ofReal C_bessel := by
    rw [C_bessel, ofReal_integral_eq_lintegral_ofReal integrableOn_abs_besselJ1_div
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu => div_nonneg (abs_nonneg _) hu.le)]
  rw [hint_eq, ← ENNReal.ofReal_mul (by positivity), M_bessel]
  congr 1
  ring

lemma lintegral_besselKernel_div_sqrt_symm {y : ℝ} (hy : 0 < y) :
    (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (|besselKernel x y| / Real.sqrt x)) =
      ENNReal.ofReal (M_bessel / Real.sqrt y) := by
  simp_rw [besselKernel_symm]
  exact lintegral_besselKernel_div_sqrt hy

lemma schur_integrable_and_bound (f : Lp ℝ 2 muPos) :
    (∀ᵐ x ∂muPos, Integrable (fun y => besselKernel x y * f y) muPos) ∧
      eLpNorm (fun x => ∫ y, besselKernel x y * f y ∂muPos) 2 muPos ≤
        ENNReal.ofReal M_bessel * eLpNorm f 2 muPos := by
  let g_prod : ℝ → ℝ → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (|besselKernel x y| * Real.sqrt y / Real.sqrt x) * ‖f y‖ₑ ^ (2 : ℝ)
  have hf_meas : AEStronglyMeasurable (fun y => (f y : ℝ)) muPos := Lp.aestronglyMeasurable f
  have hg_meas : AEMeasurable (Function.uncurry g_prod) (muPos.prod muPos) := by
    have hm1 : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (|besselKernel p.1 p.2| * Real.sqrt p.2 / Real.sqrt p.1)) :=
      ((measurable_besselKernel.abs.mul (measurable_snd.sqrt)).div (measurable_fst.sqrt)).ennreal_ofReal
    have hm2 : AEMeasurable (fun p : ℝ × ℝ => ‖f p.2‖ₑ ^ (2 : ℝ)) (muPos.prod muPos) :=
      (hf_meas.enorm.pow_const 2).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    exact hm1.aemeasurable.mul hm2
  have htonelli : (∫⁻ x, (∫⁻ y, g_prod x y ∂muPos) ∂muPos) =
      ENNReal.ofReal M_bessel * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂muPos := by
    rw [lintegral_lintegral_swap hg_meas]
    have hinner : ∀ᵐ y ∂muPos,
        (∫⁻ x, g_prod x y ∂muPos) = ENNReal.ofReal M_bessel * ‖f y‖ₑ ^ (2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy_pos : 0 < y := hy
      have hfactor : (fun x => g_prod x y) = fun x =>
          ENNReal.ofReal (|besselKernel x y| / Real.sqrt x) *
            (ENNReal.ofReal (Real.sqrt y) * ‖f y‖ₑ ^ (2 : ℝ)) := by
        ext x
        dsimp only [g_prod]
        have h1 : |besselKernel x y| * Real.sqrt y / Real.sqrt x =
            (|besselKernel x y| / Real.sqrt x) * Real.sqrt y := by ring
        rw [h1, ENNReal.ofReal_mul (by positivity), mul_assoc]
      rw [hfactor]
      have hm_x : Measurable (fun x => ENNReal.ofReal (|besselKernel x y| / Real.sqrt x)) :=
        ((measurable_besselKernel.comp (measurable_id.prodMk measurable_const)).abs.div
          Real.continuous_sqrt.measurable).ennreal_ofReal
      rw [lintegral_mul_const'' _ hm_x.aemeasurable]
      change (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (|besselKernel x y| / Real.sqrt x)) *
          (ENNReal.ofReal (Real.sqrt y) * ‖f y‖ₑ ^ (2 : ℝ)) = _
      rw [lintegral_besselKernel_div_sqrt_symm hy_pos, ← mul_assoc,
        ← ENNReal.ofReal_mul (div_nonneg M_bessel_nonneg (Real.sqrt_nonneg _))]
      have hcancel : (M_bessel / Real.sqrt y) * Real.sqrt y = M_bessel := by
        have hne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
        field_simp
      rw [hcancel]
    rw [lintegral_congr_ae hinner, lintegral_const_mul'' _ (hf_meas.enorm.pow_const 2)]
  have hf_lt_top : (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂muPos) < ⊤ := by
    have hmem : eLpNorm f 2 muPos < ⊤ := (Lp.memLp f).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat] at hmem
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    rw [hnot] at hmem
    simp at hmem
  have hdouble_lt_top : (∫⁻ x, (∫⁻ y, g_prod x y ∂muPos) ∂muPos) < ⊤ := by
    rw [htonelli]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_lt_top
  have hae_fin : ∀ᵐ x ∂muPos, (∫⁻ y, g_prod x y ∂muPos) < ⊤ :=
    ae_lt_top' (hg_meas.lintegral_prod_right') hdouble_lt_top.ne
  have hholder : ∀ x ∈ Set.Ioi (0 : ℝ),
      (∫⁻ y, ‖besselKernel x y * f y‖ₑ ∂muPos) ≤
        (ENNReal.ofReal (M_bessel / Real.sqrt x)) ^ ((1 : ℝ) / 2) *
          (ENNReal.ofReal (Real.sqrt x) * ∫⁻ y, g_prod x y ∂muPos) ^ ((1 : ℝ) / 2) := by
    intro x hx
    have hx_pos : 0 < x := hx
    let u : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.sqrt (|besselKernel x y| / Real.sqrt y))
    let v : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.sqrt (|besselKernel x y| * Real.sqrt y)) * ‖f y‖ₑ
    have hu_meas : AEMeasurable u muPos :=
      (((measurable_besselKernel.comp (measurable_const.prodMk measurable_id)).abs.div
        Real.continuous_sqrt.measurable).sqrt.ennreal_ofReal).aemeasurable
    have hv_meas : AEMeasurable v muPos :=
      ((((measurable_besselKernel.comp (measurable_const.prodMk measurable_id)).abs.mul
        Real.continuous_sqrt.measurable).sqrt.ennreal_ofReal).aemeasurable).mul hf_meas.enorm
    have huv : ∀ᵐ y ∂muPos, ‖besselKernel x y * f y‖ₑ = (u * v) y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy_pos : 0 < y := hy
      have hsq_y : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
      dsimp only [u, v, Pi.mul_apply]
      rw [enorm_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ← Real.sqrt_mul (by positivity)]
      have hprod : (|besselKernel x y| / Real.sqrt y) * (|besselKernel x y| * Real.sqrt y) =
          |besselKernel x y| ^ 2 := by
        have hne : Real.sqrt y ≠ 0 := hsq_y.ne'
        field_simp
      rw [hprod, Real.sqrt_sq (abs_nonneg _), Real.enorm_eq_ofReal_abs]
    rw [lintegral_congr_ae huv]
    have h2 : (2 : ℝ).HolderConjugate 2 := by
      rw [Real.holderConjugate_iff]
      norm_num
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq muPos h2 hu_meas hv_meas
    refine hcs.trans_eq ?_
    have hu2 : (∫⁻ y, u y ^ (2 : ℝ) ∂muPos) = ENNReal.ofReal (M_bessel / Real.sqrt x) := by
      have hueq : (fun y => u y ^ (2 : ℝ)) = fun y => ENNReal.ofReal (|besselKernel x y| / Real.sqrt y) := by
        ext y
        dsimp only [u]
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      rw [hueq]
      exact lintegral_besselKernel_div_sqrt hx_pos
    have hv2 : (∫⁻ y, v y ^ (2 : ℝ) ∂muPos) =
        ENNReal.ofReal (Real.sqrt x) * ∫⁻ y, g_prod x y ∂muPos := by
      have hveq : (fun y => v y ^ (2 : ℝ)) = fun y => ENNReal.ofReal (Real.sqrt x) * g_prod x y := by
        ext y
        dsimp only [v, g_prod]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
          ← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        have hcancel : Real.sqrt x * (|besselKernel x y| * Real.sqrt y / Real.sqrt x) =
            |besselKernel x y| * Real.sqrt y := by
          have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
          field_simp
        rw [hcancel]
      rw [hveq, lintegral_const_mul'' _ ?_]
      exact (((measurable_besselKernel.comp (measurable_const.prodMk measurable_id)).abs.mul
        Real.continuous_sqrt.measurable).div measurable_const).ennreal_ofReal.aemeasurable.mul
        (hf_meas.enorm.pow_const 2)
    rw [hu2, hv2, one_div]
  have hint_ae : ∀ᵐ x ∂muPos, Integrable (fun y => besselKernel x y * f y) muPos := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_fin] with x hx hfin
    refine ⟨?_, ?_⟩
    · exact ((measurable_besselKernel.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul hf_meas
    · rw [HasFiniteIntegral]
      refine (hholder x hx).trans_lt ?_
      refine ENNReal.mul_lt_top ?_ ?_
      · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_lt_top.ne
      · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne
  refine ⟨hint_ae, ?_⟩
  have hmeas_out : AEStronglyMeasurable (fun x => ∫ y, besselKernel x y * f y ∂muPos) muPos := by
    have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => besselKernel p.1 p.2 * f p.2) (muPos.prod muPos) :=
      measurable_besselKernel.aestronglyMeasurable.mul
        (hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact hprod_meas.integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
  have hsq_bound : (∫⁻ x, ‖∫ y, besselKernel x y * f y ∂muPos‖ₑ ^ (2 : ℝ) ∂muPos) ≤
      (ENNReal.ofReal M_bessel) ^ (2 : ℝ) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂muPos := by
    have hpt : ∀ᵐ x ∂muPos,
        ‖∫ y, besselKernel x y * f y ∂muPos‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal M_bessel * ∫⁻ y, g_prod x y ∂muPos := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := hx
      have h1 : ‖∫ y, besselKernel x y * f y ∂muPos‖ₑ ^ (2 : ℝ) ≤
          (∫⁻ y, ‖besselKernel x y * f y‖ₑ ∂muPos) ^ (2 : ℝ) := by
        gcongr
        exact enorm_integral_le_lintegral_enorm _
      have h2 : (∫⁻ y, ‖besselKernel x y * f y‖ₑ ∂muPos) ^ (2 : ℝ) ≤
          ((ENNReal.ofReal (M_bessel / Real.sqrt x)) ^ ((1 : ℝ) / 2) *
            (ENNReal.ofReal (Real.sqrt x) * ∫⁻ y, g_prod x y ∂muPos) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) := by
        gcongr
        exact hholder x hx
      refine h1.trans (h2.trans_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      simp only [one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg M_bessel_nonneg (Real.sqrt_nonneg _))]
      have hcancel : (M_bessel / Real.sqrt x) * Real.sqrt x = M_bessel := by
        have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
        field_simp
      rw [hcancel]
    calc ∫⁻ x, ‖∫ y, besselKernel x y * f y ∂muPos‖ₑ ^ (2 : ℝ) ∂muPos
        ≤ ∫⁻ x, ENNReal.ofReal M_bessel * (∫⁻ y, g_prod x y ∂muPos) ∂muPos := lintegral_mono_ae hpt
      _ = ENNReal.ofReal M_bessel * ∫⁻ x, (∫⁻ y, g_prod x y ∂muPos) ∂muPos :=
          lintegral_const_mul'' _ hg_meas.lintegral_prod_right'
      _ = ENNReal.ofReal M_bessel * (ENNReal.ofReal M_bessel * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂muPos) := by
          rw [htonelli]
      _ = (ENNReal.ofReal M_bessel) ^ (2 : ℝ) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂muPos := by
          rw [← mul_assoc, ENNReal.rpow_two, sq]
  calc (∫⁻ x, ‖∫ y, besselKernel x y * f y ∂muPos‖ₑ ^ (2 : ℝ) ∂muPos) ^ (1 / (2 : ℝ))
      ≤ ((ENNReal.ofReal M_bessel) ^ (2 : ℝ) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂muPos) ^ (1 / (2 : ℝ)) := by
        gcongr
    _ = ((ENNReal.ofReal M_bessel) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂muPos) ^ (1 / (2 : ℝ)) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = ENNReal.ofReal M_bessel * (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂muPos) ^ (1 / (2 : ℝ)) := by
        rw [← ENNReal.rpow_mul]
        simp only [one_div, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]

lemma schur_memLp (f : Lp ℝ 2 muPos) :
    MemLp (fun x => ∫ y, besselKernel x y * f y ∂muPos) 2 muPos := by
  have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => besselKernel p.1 p.2 * f p.2) (muPos.prod muPos) :=
    measurable_besselKernel.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine ⟨hprod_meas.integral_prod_right', ?_⟩
  have hbd := (schur_integrable_and_bound f).2
  refine hbd.trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f).eLpNorm_lt_top

noncomputable def opFun (f : Lp ℝ 2 muPos) : Lp ℝ 2 muPos :=
  (schur_memLp f).toLp (fun x => ∫ y, besselKernel x y * f y ∂muPos)

lemma opFun_add (f g : Lp ℝ 2 muPos) : opFun (f + g) = opFun f + opFun g := by
  dsimp only [opFun]
  rw [← MemLp.toLp_add (schur_memLp f) (schur_memLp g)]
  refine MemLp.toLp_congr (schur_memLp (f + g)) ((schur_memLp f).add (schur_memLp g)) ?_
  have hf := (schur_integrable_and_bound f).1
  have hg := (schur_integrable_and_bound g).1
  have hfg := Lp.coeFn_add f g
  filter_upwards [hf, hg] with x hfx hgx
  dsimp only [Pi.add_apply]
  have hcongr : (fun y => besselKernel x y * (f + g) y) =ᵐ[muPos]
      fun y => besselKernel x y * f y + besselKernel x y * g y := by
    filter_upwards [hfg] with y hy
    rw [hy, Pi.add_apply, mul_add]
  rw [integral_congr_ae hcongr, integral_add hfx hgx]

lemma opFun_smul (c : ℝ) (f : Lp ℝ 2 muPos) : opFun (c • f) = c • opFun f := by
  dsimp only [opFun]
  rw [← MemLp.toLp_const_smul c (schur_memLp f)]
  refine MemLp.toLp_congr (schur_memLp (c • f)) ((schur_memLp f).const_smul c) ?_
  have hcf := Lp.coeFn_smul c f
  filter_upwards with x
  dsimp only [Pi.smul_apply, smul_eq_mul]
  have hcongr : (fun y => besselKernel x y * (c • f) y) =ᵐ[muPos]
      fun y => c * (besselKernel x y * f y) := by
    filter_upwards [hcf] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul]

noncomputable def besselLinearMap : Lp ℝ 2 muPos →ₗ[ℝ] Lp ℝ 2 muPos where
  toFun := opFun
  map_add' := opFun_add
  map_smul' := opFun_smul

lemma besselLinearMap_norm_le (f : Lp ℝ 2 muPos) :
    ‖besselLinearMap f‖ ≤ M_bessel * ‖f‖ := by
  change ‖opFun f‖ ≤ M_bessel * ‖f‖
  rw [Lp.norm_def, Lp.norm_def]
  have heq : eLpNorm (opFun f) 2 muPos =
      eLpNorm (fun x => ∫ y, besselKernel x y * f y ∂muPos) 2 muPos :=
    eLpNorm_congr_ae (MemLp.coeFn_toLp (schur_memLp f))
  rw [heq]
  have hbd := (schur_integrable_and_bound f).2
  have hfin1 : eLpNorm f 2 muPos ≠ ⊤ := (Lp.memLp f).eLpNorm_lt_top.ne
  have hfin2 : ENNReal.ofReal M_bessel * eLpNorm f 2 muPos ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1
  calc (eLpNorm (fun x => ∫ y, besselKernel x y * f y ∂muPos) 2 muPos).toReal
      ≤ (ENNReal.ofReal M_bessel * eLpNorm f 2 muPos).toReal :=
        ENNReal.toReal_mono hfin2 hbd
    _ = (ENNReal.ofReal M_bessel).toReal * (eLpNorm f 2 muPos).toReal :=
        ENNReal.toReal_mul
    _ = M_bessel * (eLpNorm f 2 muPos).toReal := by
        rw [ENNReal.toReal_ofReal M_bessel_nonneg]

noncomputable def besselOp : Lp ℝ 2 muPos →L[ℝ] Lp ℝ 2 muPos :=
  besselLinearMap.mkContinuous M_bessel besselLinearMap_norm_le

end Schur

end OMA.S_mo_363550.Proof

theorem OMA.solution : type_of% @OMA.S_mo_363550.main := by
  refine ⟨OMA.S_mo_363550.Proof.besselOp, fun f => ?_⟩
  have hint := (OMA.S_mo_363550.Proof.schur_integrable_and_bound f).1
  have hcoe : (OMA.S_mo_363550.Proof.besselOp f : ℝ → ℝ) =ᵐ[OMA.S_mo_363550.muPos]
      fun x => ∫ y, OMA.S_mo_363550.besselKernel x y * f y ∂OMA.S_mo_363550.muPos :=
    MeasureTheory.MemLp.coeFn_toLp (OMA.S_mo_363550.Proof.schur_memLp f)
  filter_upwards [hint, hcoe] with x hx1 hx2
  exact ⟨hx1, hx2⟩
