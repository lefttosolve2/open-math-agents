import OMAStatements.S_mo_275775

open Real Filter Set OMA.S_mo_275775
open scoped Topology

namespace OMA.X_mo_275775

lemma cos_pos_Ico {x : ℝ} (hx : x ∈ Ico 0 (π / 2)) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩

lemma tan_cubic {x : ℝ} (hx : x ∈ Ico 0 (π / 2)) : x + x ^ 3 / 3 ≤ tan x := by
  let S := Ico 0 (π / 2)
  let f (t : ℝ) := tan t - t - t^3 / 3
  have hder (t : ℝ) (ht : t ∈ S) : HasDerivAt f (tan t^2 - t^2) t := by
    have hc := (cos_pos_Ico ht).ne'
    have hp : HasDerivAt (fun y : ℝ => y^3 / 3) (3 * t^2 * 1 / 3) t := by
      simpa using (hasDerivAt_pow 3 t).div_const (3 : ℝ)
    have hd' : HasDerivAt f (1 / cos t^2 - 1 - 3 * t^2 * 1 / 3) t :=
      ((hasDerivAt_tan hc).sub (hasDerivAt_id' t)).sub hp
    have he : 1 / cos t^2 - 1 - 3 * t^2 * 1 / 3 = tan t^2 - t^2 := by
      rw [one_div, ← inv_one_add_tan_sq hc, inv_inv]
      ring
    rwa [he] at hd'
  have hmon : MonotoneOn f S := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · exact fun t ht => (hder t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ S := interior_subset ht
      rw [(hder t ht').deriv]
      exact sub_nonneg.mpr (pow_le_pow_left₀ ht'.1 (le_tan ht'.1 ht'.2) _)
  have h0 : 0 ∈ S := ⟨le_rfl, by positivity⟩
  have h := hmon h0 hx hx.1
  norm_num [f] at h
  linarith

lemma cos_square_bound {x : ℝ} (hx : x ∈ Ico 0 (π / 2)) :
    cos x ^ 2 ≤ exp (-(x^2 + x^4/6)) := by
  let S := Ico 0 (π / 2)
  let f (t : ℝ) := log (cos t) + t^2/2 + t^4/12
  have hder (t : ℝ) (ht : t ∈ S) : HasDerivAt f (-tan t + t + t^3/3) t := by
    have hc := (cos_pos_Ico ht).ne'
    have h2 : HasDerivAt (fun y : ℝ => y^2 / 2) (2 * t^1 * 1 / 2) t := by
      simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    have h4 : HasDerivAt (fun y : ℝ => y^4 / 12) (4 * t^3 * 1 / 12) t := by
      simpa using (hasDerivAt_pow 4 t).div_const (12 : ℝ)
    have hd' : HasDerivAt f ((cos t)⁻¹ * -sin t + 2 * t^1 * 1 / 2 +
        4 * t^3 * 1 / 12) t :=
      (((hasDerivAt_log hc).comp t (hasDerivAt_cos t)).add h2).add h4
    have he : (cos t)⁻¹ * -sin t + 2 * t^1 * 1 / 2 + 4 * t^3 * 1 / 12 =
        -tan t + t + t^3/3 := by
      rw [tan_eq_sin_div_cos, div_eq_mul_inv]
      ring
    rwa [he] at hd'
  have hmon : AntitoneOn f S := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
    · exact fun t ht => (hder t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ S := interior_subset ht
      rw [(hder t ht').deriv]
      linarith [tan_cubic ht']
  have h0 : 0 ∈ S := ⟨le_rfl, by positivity⟩
  have h := hmon h0 hx hx.1
  norm_num [f] at h
  rw [← exp_log (pow_pos (cos_pos_Ico hx) 2), log_pow, exp_le_exp]
  push_cast
  linarith

lemma log_four_lt : log (4 : ℝ) < 7 / 5 := by
  have h : (2 : ℝ) < exp (7 / 10 : ℝ) := by
    have hsum := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 10 by norm_num) 4
    norm_num [Finset.sum_range_succ] at hsum
    linarith
  have hlog : log (2 : ℝ) < 7 / 10 := (log_lt_iff_lt_exp (by norm_num)).mpr h
  rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
  norm_num
  linarith

noncomputable def scale (m : ℕ) : ℝ := (m : ℝ) * ((m : ℝ) + 1)
noncomputable def theta (m : ℕ) : ℝ := π / ((m : ℝ) + 1)
noncomputable def c : ℝ := 6 * log 4

lemma power_exp (m : ℕ) : power m = 4 * exp (-c / scale m) := by
  rw [power, charge, rpow_def_of_pos (show (0 : ℝ) < 4 by norm_num)]
  change exp (log 4 * (1 - 6 / scale m)) = _
  rw [show log 4 * (1 - 6 / scale m) = log 4 + -c / scale m by unfold c; ring,
    exp_add, exp_log (by norm_num)]

lemma exponent_gap (m : ℕ) (hm : 4 ≤ m) : c / scale m < theta m ^ 2 + theta m ^ 4 / 6 := by
  let M : ℝ := m
  have hm4 : 4 ≤ M := by change (4 : ℝ) ≤ (m : ℝ); exact_mod_cast hm
  have hm₀ : 0 < M := by linarith
  have hm₁ : 0 < M + 1 := by positivity
  have hc : c < 6 * (7/5 : ℝ) := by unfold c; linarith [log_four_lt]
  have hcomp : (3.14 : ℝ) / (M + 1) ≤ theta m :=
    div_le_div_of_nonneg_right pi_gt_d2.le hm₁.le
  have hsmall : 0 ≤ (3.14 : ℝ) / (M + 1) := by positivity
  refine (div_lt_div_of_pos_right hc (mul_pos hm₀ hm₁)).trans_le ?_
  change 6 * (7/5 : ℝ) / (M * (M + 1)) ≤ theta m ^ 2 + theta m ^ 4 / 6
  trans ((3.14 : ℝ) / (M + 1))^2 + ((3.14 : ℝ) / (M + 1))^4/6
  · by_cases hm6 : 6 ≤ m
    · have h6 : 6 ≤ M := by change (6 : ℝ) ≤ (m : ℝ); exact_mod_cast hm6
      have hlinear : 6 * (7/5 : ℝ) * (M + 1) < (3.14 : ℝ)^2 * M := by
        norm_num
        linarith
      have hmultip := mul_lt_mul_of_pos_right hlinear hm₁
      have hquad : 6 * (7/5 : ℝ) / (M * (M + 1)) < ((3.14 : ℝ) / (M + 1))^2 := by
        rw [div_pow]
        apply (div_lt_div_iff₀ (mul_pos hm₀ hm₁) (pow_pos hm₁ _)).mpr
        nlinarith only [hmultip]
      exact hquad.le.trans (le_add_of_nonneg_right (by positivity))
    · dsimp only [M]
      interval_cases m <;> norm_num
  · gcongr

lemma power_strict (m : ℕ) (hm : 4 ≤ m) : berahaNext m < power m := by
  have hθ : theta m ∈ Ico 0 (π/2) := by
    have hm₀ : (4 : ℝ) ≤ m := by exact_mod_cast hm
    refine ⟨by unfold theta; positivity, ?_⟩
    unfold theta
    exact div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)
  rw [power_exp]
  change 4 * cos (theta m)^2 < 4 * exp (-c / scale m)
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply (cos_square_bound hθ).trans_lt
  rw [exp_lt_exp, neg_div]
  exact neg_lt_neg (exponent_gap m hm)

lemma limit_gap : Tendsto (fun m => scale m * (power m - berahaNext m))
    atTop (𝓝 (4 * (π^2 - c))) := by
  let b (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  let u (m : ℕ) : ℝ := -c / scale m
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htheta : Tendsto theta atTop (𝓝 0) := by
    have hh (m : ℕ) : π * b m = theta m := by unfold b theta; ring
    simpa only [hh, mul_zero] using hb.const_mul π
  have htheta' : Tendsto theta atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨htheta, Eventually.of_forall fun m => ?_⟩
    exact (show 0 < theta m by unfold theta; positivity).ne'
  have hu : Tendsto u atTop (𝓝 0) := by
    have hm := tendsto_const_div_atTop_nhds_zero_nat (-c)
    simpa [u, scale, b, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hb.mul hm
  have hc : 0 < c := mul_pos (by norm_num) (log_pos (by norm_num))
  have hu' : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hu, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hmp : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt hm)
    exact div_ne_zero (neg_ne_zero.mpr hc.ne') (mul_pos hmp (by positivity)).ne'
  have hSin : Tendsto (fun t : ℝ => sin t / t) (𝓝[≠] 0) (𝓝 1) := by
    have he : slope sin 0 = fun t : ℝ => sin t / t := by funext t; simp [slope_def_field]
    simpa only [he, cos_zero] using (hasDerivAt_sin 0).tendsto_slope
  have hExp : Tendsto (fun t : ℝ => (exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
    have he : slope exp 0 = fun t : ℝ => (exp t - 1) / t := by funext t; simp [slope_def_field]
    simpa only [he, exp_zero] using (hasDerivAt_exp 0).tendsto_slope
  have hS : Tendsto (fun m => scale m * sin (theta m)^2) atTop (𝓝 (π^2)) := by
    have hcoeff : Tendsto (fun m => π^2 * (1 - b m)) atTop (𝓝 (π^2)) := by
      simpa using (tendsto_const_nhds.sub hb : Tendsto (fun m => (1 : ℝ) - b m) _ _).const_mul (π^2)
    have hprod := hcoeff.mul ((hSin.comp htheta').pow 2)
    simp only [one_pow, mul_one] at hprod
    apply hprod.congr'
    apply Eventually.of_forall
    intro m
    change π^2 * (1 - b m) * (sin (theta m) / theta m)^2 = _
    have hn : (m : ℝ) + 1 ≠ 0 := by positivity
    unfold b theta scale
    field_simp [hn, pi_ne_zero]
    ring
  have hE : Tendsto (fun m => scale m * (exp (u m) - 1)) atTop (𝓝 (-c)) := by
    have hquot := (hExp.comp hu').const_mul (-c)
    simp only [mul_one] at hquot
    apply hquot.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hn : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt hm)
    have hs : scale m ≠ 0 := (mul_pos hn (by positivity)).ne'
    change -c * ((exp (u m) - 1) / u m) = _
    rw [show u m = -c / scale m from rfl, div_div_eq_mul_div]
    field_simp [hc.ne', hs]
  have htarget := (hE.add hS).const_mul 4
  rw [show 4 * (-c + π^2) = 4 * (π^2 - c) by ring] at htarget
  apply htarget.congr'
  apply Eventually.of_forall
  intro m
  change 4 * (scale m * (exp (u m) - 1) + scale m * sin (theta m)^2) =
    scale m * (power m - berahaNext m)
  rw [power_exp, show berahaNext m = 4 * cos (theta m)^2 from rfl]
  change 4 * (scale m * (exp (u m) - 1) + scale m * sin (theta m)^2) =
    scale m * (4 * exp (u m) - 4 * cos (theta m)^2)
  linear_combination (4 * scale m) * (sin_sq_add_cos_sq (theta m))

end OMA.X_mo_275775

open OMA.X_mo_275775

theorem OMA.solution : type_of% @OMA.S_mo_275775.main := by
  refine ⟨?_, limit_gap⟩
  intro m hm
  by_cases hm4 : 4 ≤ m
  · have hs := power_strict m hm4
    exact ⟨hs.le, ⟨fun he => False.elim (hs.ne he), fun h => by omega⟩⟩
  · have he : berahaNext m = power m := by
      interval_cases m
      · norm_num [berahaNext, power, charge, cos_pi_div_three]
      · norm_num [berahaNext, power, charge, cos_pi_div_four, ← Real.sqrt_eq_rpow, div_pow, Real.sq_sqrt]
    exact ⟨he.le, ⟨fun _ => by omega, fun _ => he⟩⟩
