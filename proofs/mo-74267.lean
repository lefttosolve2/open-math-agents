import OMAStatements.S_mo_74267
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Set MeasureTheory Filter OMA.S_mo_74267
open scoped Topology

private lemma hp {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 < h u := by
  unfold h
  linarith [Real.rpow_le_one hu.1 hu.2 (show (0:ℝ) ≤ 1/4 by norm_num)]

private lemma lower {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) : 1 ≤ den u := by
  have h := Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2 (show (3/4:ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at h
  unfold den
  linarith [hu.1]

private lemma dh {u : ℝ} (hu : 0 < u) : deriv h u = -(u^(3/4:ℝ))⁻¹ / 8 := by
  have d := ((((hasDerivAt_id' u).rpow_const (p := (1/4:ℝ)) (Or.inl hu.ne')).div_const 2).const_sub 1)
  unfold h
  rw [d.deriv, show (1/4:ℝ)-1 = -(3/4) by norm_num, Real.rpow_neg hu.le]
  ring

private lemma db {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    deriv b u = -(6*u^(-(1/4):ℝ) - 5) / (den u)^2 := by
  have d : HasDerivAt den (6*u^(-(1/4):ℝ) - 5) u := by
    have d₁ := ((hasDerivAt_id' u).rpow_const (p := (3/4:ℝ)) (Or.inl hu.1.ne')).const_mul 8
    have d₂ := (d₁.const_add 1).sub ((hasDerivAt_id' u).const_mul 5)
    rw [show 8 * (1 * (3/4:ℝ) * u ^ ((3/4:ℝ)-1)) - 5 * 1 = 6*u^(-(1/4):ℝ) - 5 by
      rw [show (3/4:ℝ)-1 = -(1/4) by norm_num]; ring] at d₂
    exact d₂
  exact (d.inv (by linarith [lower hu])).deriv

private lemma analytic {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) : AnalyticAt ℝ b u := by
  have pow : AnalyticAt ℝ (fun x : ℝ => x^(3/4:ℝ)) u := by
    have hg : AnalyticAt ℝ (fun x => Real.exp (Real.log x * (3/4))) u :=
      analyticAt_rexp.comp ((analyticAt_log hu.1).mul analyticAt_const)
    apply hg.congr
    filter_upwards [lt_mem_nhds hu.1] with x hx using (Real.rpow_def_of_pos hx _).symm
  have hd : AnalyticAt ℝ den u :=
    (analyticAt_const.add (analyticAt_const.mul pow)).sub (analyticAt_const.mul analyticAt_id)
  exact hd.inv (by linarith [lower hu])

private lemma cubic : IntegrableOn (fun u => |deriv b u|^3) (Ioo 0 1) := by
  have integr : IntegrableOn (fun u : ℝ => u^(-(3/4):ℝ)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  apply (integr.const_mul (11^3 : ℝ)).mono'
  · have hc : ContinuousOn (fun u => |deriv b u|^3) (Ioo 0 1) := by
      intro u hu
      exact ((analytic (show u ∈ Ioc (0:ℝ) 1 from ⟨hu.1, hu.2.le⟩)).deriv.continuousAt.abs.pow 3).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu' : u ∈ Ioc (0:ℝ) 1 := ⟨hu.1, hu.2.le⟩
    have hp : 1 ≤ u^(-(1/4):ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2.le (show -(1/4:ℝ) ≤ 0 by norm_num)
    have h : |deriv b u| ≤ 11 * u^(-(1/4):ℝ) := by
      rw [db hu', abs_div, abs_neg, abs_of_nonneg (sq_nonneg (den u))]
      have hden : 1 ≤ (den u)^2 := by nlinarith [lower hu']
      apply (div_le_self (abs_nonneg _) hden).trans
      rw [abs_le]
      constructor <;> linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hi := pow_le_pow_left₀ (abs_nonneg _) h 3
    rw [mul_pow, ← Real.rpow_mul_natCast hu.1.le, show -(1/4:ℝ) * (↑(3:ℕ)) = -(3/4) by norm_num] at hi
    exact hi


theorem OMA.solution : type_of% @OMA.S_mo_74267.main := by
  have anti : StrictAntiOn R (Icc 0 1) := by
    intro x hx y hy xy
    have le : h y ≤ h x := by
      unfold h
      linarith [Real.rpow_le_rpow hx.1 xy.le (show (0:ℝ) ≤ 1/4 by norm_num)]
    unfold R
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (sub_lt_sub_left xy 1)
      (sq_pos_of_pos (hp hy)))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp hy).le le 2) (sub_nonneg.mpr hx.2)
  have a : R 0 = 1 := by simp [R, h]
  have z : R 1 = 0 := by simp [R]
  refine ⟨anti, ?_, ?_, cubic, ?_⟩
  · have c : Continuous R := by unfold R h; fun_prop (disch := norm_num)
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨z.ge.trans (anti.antitoneOn hu (right_mem_Icc.mpr zero_le_one) hu.2),
        (anti.antitoneOn (left_mem_Icc.mpr zero_le_one) hu hu.1).trans a.le⟩
    · simpa only [a,z] using intermediate_value_Icc' zero_le_one c.continuousOn
  · intro u hu
    have e : 0 < den u := lt_of_lt_of_le zero_lt_one (lower hu)
    have hpos := hp (show u ∈ Icc (0:ℝ) 1 from ⟨hu.1.le,hu.2⟩)
    have bp : 0 < b u := inv_pos.mpr e
    have bl : b u ≤ 1 := inv_le_one_of_one_le₀ (lower hu)
    refine ⟨analytic hu, hpos, bp, bl, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (mul_le_of_le_one_right (sub_nonneg.mpr hu.2) bl)
        (sub_lt_self _ hu.1)
    · rw [dh hu.1]
      apply sub_pos.mpr
      exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.2)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
          (inv_nonneg.mpr (Real.rpow_nonneg hu.1.le _))) (by norm_num))) hpos
    · have eq : u^(1/4:ℝ) * u^(3/4:ℝ) = u := by
        rw [← Real.rpow_add hu.1, show (1/4:ℝ) + 3/4 = 1 by norm_num, Real.rpow_one]
      have r : 0 < u^(3/4:ℝ) := Real.rpow_pos_of_pos hu.1 _
      rw [dh hu.1]
      unfold b h
      field_simp
      unfold den
      linarith
  · intro C
    have t := tendsto_rpow_neg_nhdsGT_zero (show -(3/4:ℝ) < 0 by norm_num)
    have ev : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u < 1/2 ∧ 16*C < u^(-(3/4):ℝ) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)), t.eventually (eventually_gt_atTop (16*C))]
        with u hu low high using ⟨hu, low, high⟩
    obtain ⟨u, hu, low, high⟩ := ev.exists
    refine ⟨u, ⟨hu, by linarith⟩, ?_⟩
    rw [Real.rpow_neg hu.le] at high
    rw [dh hu, abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by norm_num)]
    nlinarith [inv_pos.mpr (Real.rpow_pos_of_pos hu (3/4:ℝ))]
