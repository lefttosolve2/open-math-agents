import OMAReductions.R_mo_403839_R1

-- Reduction mo-403839.R1.H3.R1 of step mo-403839.R1.H3
-- Credit: @para1lel

namespace OMA.R_mo_403839_R1_H3_R1

open Filter MeasureTheory Set OMA.S_mo_403839
open scoped Asymptotics Topology Interval

/-- Regularity of the prime-counting error away from the logarithmic singularity,
and absolute convergence against the inverse-square weight at infinity. -/
def H1 : Prop :=
  (∀ b : ℝ, 2 ≤ b → IntervalIntegrable primeCountingError volume 2 b) ∧
  ∃ a : ℝ, IntegrableOn (fun t => primeCountingError t / t ^ 2) (Ioi a)

/-- The arithmetic estimate on the ordinary primitive. The natural scale is
`x^(3/2) / log x` for a bound obtained by integrating the explicit formula. -/
def H2 : Prop :=
  (fun x : ℝ => ∫ t in (2 : ℝ)..x, primeCountingError t)
    =O[atTop] (fun x : ℝ => x ^ (3 / 2 : ℝ) / Real.log x)

theorem finite_parts {f : ℝ → ℝ} {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y)
    (hf : IntervalIntegrable f volume 2 y) :
    let F := fun t => ∫ u in (2 : ℝ)..t, f u
    (∫ t in x..y, f t / t ^ 2) = F y / y ^ 2 - F x / x ^ 2 +
      2 * ∫ t in x..y, F t / t ^ 3 := by
  dsimp only
  let F := fun t => ∫ u in (2 : ℝ)..t, f u
  have hF := hf.absolutelyContinuousOnInterval_intervalIntegral (c := 2) left_mem_uIcc
  have hsub : [[x, y]] ⊆ [[(2 : ℝ), y]] := by
    rw [uIcc_of_le hxy, uIcc_of_le (hx.trans hxy)]
    exact Icc_subset_Icc_left hx
  have hF' : AbsolutelyContinuousOnInterval F x y := hF.mono hsub
  have hg : ContDiffOn ℝ 1 (fun t : ℝ => (t ^ 2)⁻¹) [[x, y]] := by
    apply (contDiffOn_id.pow 2).inv
    intro t ht
    rw [uIcc_of_le hxy] at ht
    exact pow_ne_zero _ (show 0 < t by linarith [ht.1]).ne'
  have hparts := hg.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hF'
  have hleft : (∫ t in x..y, (t ^ 2)⁻¹ * deriv F t) = ∫ t in x..y, f t / t ^ 2 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf.ae_hasDerivAt_integral] with t ht htx
    have hd : deriv F t = f t := (ht (hsub (uIoc_subset_uIcc htx)) 2 left_mem_uIcc).deriv
    rw [hd, div_eq_mul_inv, mul_comm]
  have hright : (∫ t in x..y, deriv (fun u : ℝ => (u ^ 2)⁻¹) t * F t) =
      (-2) * (∫ t in x..y, F t / t ^ 3) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have hne : t ≠ 0 := by rw [uIcc_of_le hxy] at ht; exact (show 0 < t by linarith [ht.1]).ne'
    change deriv (fun u : ℝ => (u ^ 2)⁻¹) t * F t = -2 * (F t / t ^ 3)
    have hd : deriv (fun u : ℝ => (u ^ 2)⁻¹) t = -(2 * t) / (t ^ 2) ^ 2 := by
      rw [show (fun u : ℝ => (u ^ 2)⁻¹) = (id ^ 2)⁻¹ by funext u; rfl]
      simpa using (((hasDerivAt_id t).pow 2).inv (pow_ne_zero 2 hne)).deriv
    rw [hd]
    field_simp
  rw [hleft, hright] at hparts
  change (∫ t in x..y, f t / t ^ 2) = F y / y ^ 2 - F x / x ^ 2 +
    2 * ∫ t in x..y, F t / t ^ 3
  rw [div_eq_inv_mul (F y), div_eq_inv_mul (F x)]
  linarith only [hparts]

theorem divide_power {t : ℝ} (ht : 0 < t) :
    t ^ (3 / 2 : ℝ) / t ^ 2 = t ^ (-(1 / 2) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_sub ht]
  norm_num

theorem kernel_power {t : ℝ} (ht : 0 < t) :
    t ^ (3 / 2 : ℝ) / t ^ 3 = t ^ (-(3 / 2) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_sub ht]
  norm_num

theorem tail_from_primitive {f : ℝ → ℝ}
    (hloc : ∀ b : ℝ, 2 ≤ b → IntervalIntegrable f volume 2 b)
    {a : ℝ} (htail : IntegrableOn (fun t => f t / t ^ 2) (Ioi a))
    (hbound : (fun x : ℝ => ∫ t in (2 : ℝ)..x, f t)
      =O[atTop] (fun x : ℝ => x ^ (3 / 2 : ℝ) / Real.log x)) :
    (fun x : ℝ => ∫ t in Ioi x, f t / t ^ 2)
      =O[atTop] (fun x : ℝ => 1 / (Real.sqrt x * Real.log x)) := by
  let F := fun x => ∫ t in (2 : ℝ)..x, f t
  obtain ⟨C, hC, hbound⟩ := hbound.exists_pos
  obtain ⟨b, hb⟩ := eventually_atTop.mp hbound.bound
  have hbound' {t : ℝ} (ht : 2 ≤ t) (hbt : b ≤ t) :
      ‖F t‖ ≤ C * (t ^ (3 / 2 : ℝ) / Real.log t) := by
    simpa only [Real.norm_of_nonneg (show 0 ≤ t ^ (3 / 2 : ℝ) / Real.log t from
      div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg (by linarith)))] using hb t hbt
  have hend : Tendsto (fun t => F t / t ^ 2) atTop (𝓝 0) := by
    have hz : Tendsto (fun t : ℝ => C * t ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_ge_atTop (max b 2), Real.tendsto_log_atTop.eventually_ge_atTop 1] with t ht hlog
    have hp : 0 < t := by linarith [le_of_max_le_right ht]
    rw [norm_div, Real.norm_of_nonneg (sq_nonneg t), ← divide_power hp, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg t)
    exact (hbound' (le_of_max_le_right ht) (le_of_max_le_left ht)).trans
      (mul_le_mul_of_nonneg_left (div_le_self (Real.rpow_nonneg hp.le _) hlog) hC.le)
  refine Asymptotics.IsBigO.of_bound (5 * C) ?_
  filter_upwards [eventually_ge_atTop (max a (max b 2))] with x hx
  have ha : a ≤ x := le_of_max_le_left hx
  have hbx : b ≤ x := le_of_max_le_left (le_of_max_le_right hx)
  have h2x : 2 ≤ x := le_of_max_le_right (le_of_max_le_right hx)
  have hxp : 0 < x := by linarith
  have hlogx := Real.log_pos (show 1 < x by linarith)
  have hroot := Real.sqrt_pos.2 hxp
  let K := fun t : ℝ => F t / t ^ 3
  have hmajor : ∀ t ∈ Ioi x, ‖K t‖ ≤ C / Real.log x * t ^ (-(3 / 2) : ℝ) := by
    intro t ht
    have hxt : x < t := ht
    have htp := hxp.trans hxt
    have hlog := Real.log_le_log hxp hxt.le
    change ‖F t / t ^ 3‖ ≤ _
    rw [norm_div, Real.norm_of_nonneg (pow_nonneg htp.le _), ← kernel_power htp, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_nonneg htp.le _)
    refine (hbound' (h2x.trans hxt.le) (hbx.trans hxt.le)).trans ?_
    calc
      C * (t ^ (3 / 2 : ℝ) / Real.log t) ≤ C * (t ^ (3 / 2 : ℝ) / Real.log x) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hlogx hlog) hC.le
      _ = _ := by ring
  have hcont : ContinuousOn F (Ici 2) := by
    intro t ht
    have hi := hloc (t + 1) (by linarith [ht.out])
    have hA := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 2) left_mem_uIcc
    have hinterval : Icc 2 (t + 1) ∈ 𝓝[Ici 2] t := by
      exact mem_of_superset (inter_mem_nhdsWithin (Ici 2)
        (Iio_mem_nhds (show t < t + 1 by linarith))) (fun u hu => ⟨hu.1, hu.2.le⟩)
    have hcon := hA.continuousOn t (by rw [uIcc_of_le (show 2 ≤ t + 1 by linarith [ht.out])]; exact ⟨ht, by linarith⟩)
    rw [uIcc_of_le (show 2 ≤ t + 1 by linarith [ht.out])] at hcon
    exact hcon.mono_of_mem_nhdsWithin hinterval
  have hm : IntegrableOn (fun t : ℝ => C / Real.log x * t ^ (-(3 / 2) : ℝ)) (Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hxp).const_mul _
  have hkmeas : AEStronglyMeasurable K (volume.restrict (Ioi x)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.div (hcont.mono (fun t ht => h2x.trans ht.out.le)) (by fun_prop)
    exact fun t ht => pow_ne_zero _ (hxp.trans ht.out).ne'
  have hma : ∀ᵐ t ∂volume.restrict (Ioi x), ‖K t‖ ≤ C / Real.log x * t ^ (-(3 / 2) : ℝ) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hmajor)
  have hk : IntegrableOn K (Ioi x) := hm.mono' hkmeas hma
  have hKbound : ‖∫ t in Ioi x, K t‖ ≤ 2 * C / (Real.sqrt x * Real.log x) := by
    have h := norm_integral_le_of_norm_le hm hma
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hxp] at h
    norm_num [Real.rpow_neg hxp.le, ← Real.sqrt_eq_rpow] at h
    convert h using 1 <;> first | rfl | ring
  have hs : Tendsto (fun y => ∫ t in x..y, f t / t ^ 2) atTop
      (𝓝 (∫ t in Ioi x, f t / t ^ 2)) :=
    intervalIntegral_tendsto_integral_Ioi x (htail.mono_set (Ioi_subset_Ioi ha)) tendsto_id
  have hs' := intervalIntegral_tendsto_integral_Ioi x hk tendsto_id
  have heq : (∫ t in Ioi x, f t / t ^ 2) = -(F x / x ^ 2) + 2 * ∫ t in Ioi x, K t := by
    apply tendsto_nhds_unique hs
    simp only [← zero_sub (F x / x ^ 2)]
    apply Tendsto.congr' _ ((hend.sub_const (F x / x ^ 2)).add (hs'.const_mul 2))
    filter_upwards [eventually_ge_atTop x] with y hy
    exact (finite_parts h2x hy (hloc y (h2x.trans hy))).symm
  have hstart : ‖F x / x ^ 2‖ ≤ C / (Real.sqrt x * Real.log x) := by
    rw [norm_div, Real.norm_of_nonneg (sq_nonneg x)]
    calc
      _ ≤ C * (x ^ (3 / 2 : ℝ) / Real.log x) / x ^ 2 :=
        div_le_div_of_nonneg_right (hbound' h2x hbx) (sq_nonneg x)
      _ = _ := by
        rw [mul_div_assoc, div_right_comm, divide_power hxp, Real.rpow_neg hxp.le,
          ← Real.sqrt_eq_rpow]
        field_simp
  have hden : 0 < Real.sqrt x * Real.log x := mul_pos hroot hlogx
  rw [heq, Real.norm_of_nonneg (div_nonneg zero_le_one hden.le)]
  calc
    _ ≤ ‖-(F x / x ^ 2)‖ + ‖2 * (∫ t in Ioi x, K t)‖ := norm_add_le _ _
    _ ≤ C / (Real.sqrt x * Real.log x) + 2 * (2 * C / (Real.sqrt x * Real.log x)) := by
      simpa only [norm_neg, norm_mul, Real.norm_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)] using
        add_le_add hstart (mul_le_mul_of_nonneg_left hKbound (by norm_num : (0 : ℝ) ≤ 2))
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_mo_403839_R1.H3 := by
  rintro ⟨hloc, a, htail⟩ hprim
  apply (tail_from_primitive hloc htail hprim).trans
  apply Asymptotics.IsBigO.of_bound 1
  have hlog := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).eventually_ge_atTop 1
  filter_upwards [hlog, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  change 1 ≤ Real.log (Real.log (Real.log x)) at hx
  have hx' : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hden := mul_pos (Real.sqrt_pos.2 hx') hl
  rw [one_mul, Real.norm_of_nonneg (div_nonneg zero_le_one hden.le),
    Real.norm_of_nonneg (div_nonneg (zero_le_one.trans hx) hden.le)]
  exact div_le_div_of_nonneg_right hx hden.le

end OMA.R_mo_403839_R1_H3_R1
