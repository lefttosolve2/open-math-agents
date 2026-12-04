import OMAStatements.S_mo_275775
import Mathlib

open Real Filter OMA.S_mo_275775
open scoped Topology

private lemma power_form (m : ℕ) : power m = 4 * exp (-(6*log 4) / ((m:ℝ)*(m+1))) := by
  rw [power, charge, rpow_def_of_pos (by norm_num)]
  conv_lhs => arg 1; equals log 4 + (-(6*log 4) / ((m:ℝ)*(m+1))) => ring
  rw [exp_add, exp_log (by norm_num : (0:ℝ)<4)]

private lemma small4 : berahaNext 4 < power 4 := by
  norm_num [berahaNext,power,charge]
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 10 ≠ 0)).mp
  rw [← rpow_natCast (4 ^ (7/10:ℝ)) 10, ← rpow_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num
  have hh := (sqrt_lt' (by norm_num : (0:ℝ)<2.24)).2 (by norm_num : (5:ℝ)<2.24^2)
  have b : 4*((1+√5)/4)^2 < 2.63 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  exact (pow_lt_pow_left₀ b (by positivity) (by decide : 10 ≠ 0)).trans (by norm_num)

private lemma small5 : berahaNext 5 < power 5 := by
  norm_num [berahaNext,power,charge]
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).mp
  rw [← rpow_natCast (4 ^ (4/5:ℝ)) 5, ← rpow_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num [div_pow, sq_sqrt]

private lemma asymp : Tendsto (fun m : ℕ => (m:ℝ)*(m+1)*(power m - berahaNext m)) atTop (𝓝 (4*(π^2 - 6*log 4))) := by
  let t := fun m : ℕ => ((m:ℝ)+1)⁻¹
  let u := fun m : ℕ => -(6*log 4) / ((m:ℝ)*(m+1))
  have ht : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun m : ℕ => (show (m:ℝ) ≤ m+1 by linarith)) tendsto_natCast_atTop_atTop)
  have hn : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto u atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [u,t,div_eq_mul_inv,mul_assoc] using (tendsto_const_nhds (x := -(6*log 4))).mul (ht.mul hn)
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
  have hv : Tendsto (fun m => π*t m) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using ht.const_mul π, Eventually.of_forall (fun m => by change π*((m:ℝ)+1)⁻¹ ≠ 0; positivity)⟩
  have he := (hasDerivAt_exp 0).tendsto_slope_zero.comp hu
  have hs := (hasDerivAt_sin 0).tendsto_slope_zero.comp hv
  simp [Function.comp_def,smul_eq_mul] at he hs
  have hr := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  have H := ((he.const_mul (-(6*log 4))).add (((hr.mul (hs.pow 2)).const_mul (π^2)))).const_mul 4
  apply Tendsto.congr' _ (by simpa [add_comm,sub_eq_add_neg] using H)
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl : log 4 ≠ 0 := (log_pos (by norm_num)).ne'
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,t,u,power_form,berahaNext,← div_eq_mul_inv]
  have htr := sin_sq_add_cos_sq (π/((m:ℝ)+1))
  field_simp [hl,hp.ne',show (m:ℝ)+1 ≠ 0 by positivity] <;> ring_nf at * <;> nlinarith

private lemma gaussian {x : ℝ} (hx : 0 ≤ x) (hp : x < π/2) : cos x ^ 2 ≤ exp (-(x^2)) := by
  let f := fun t : ℝ => log (cos t) + t^2 / 2
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 x) : HasDerivAt f ((cos t)⁻¹ * -sin t + (2*t)/2) t := by
    have hc := cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [ht.1, pi_pos], ht.2.trans_lt hp⟩)
    have H := ((hasDerivAt_log hc.ne').comp t (hasDerivAt_cos t)).add (((hasDerivAt_id t).pow 2).div_const 2)
    simpa [f,Function.comp_def,Pi.add_def] using H
  have ha : AntitoneOn f (Set.Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have hm := interior_subset ht
    rw [(hd t hm).deriv]
    have hh := le_tan hm.1 (hm.2.trans_lt hp)
    rw [tan_eq_sin_div_cos, div_eq_mul_inv] at hh
    linarith
  have hh := ha (show 0 ∈ Set.Icc 0 x from ⟨le_rfl,hx⟩) (show x ∈ Set.Icc 0 x from ⟨hx,le_rfl⟩) hx
  simp [f] at hh
  have hc := cos_pos_of_mem_Ioo (show x ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hp⟩)
  calc cos x ^ 2 = exp (log (cos x) + log (cos x)) := by rw [exp_add, exp_log hc]; ring
       _ ≤ _ := exp_le_exp.mpr (by linarith)

private lemma large (m : ℕ) (hm : 6 ≤ m) : berahaNext m < power m := by
  have h : (6:ℝ) ≤ m := by exact_mod_cast hm
  have d : 0 < (m:ℝ)+1 := by positivity
  have p : 0 < (m:ℝ) := by linarith
  have hg := gaussian (x := π / ((m:ℝ)+1)) (by positivity) ((div_lt_iff₀ d).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr h) pi_pos.le,pi_pos]))
  rw [power_form, berahaNext]
  apply mul_lt_mul_of_pos_left (hg.trans_lt (exp_lt_exp.mpr ?_)) (by norm_num)
  have hl : log 4 < 1.39 := by rw [show (4:ℝ)=2*2 by norm_num, log_mul (by norm_num) (by norm_num)]; linarith [log_two_lt_d9]
  have hp : 9.85 < π^2 := by nlinarith [pi_gt_d2, sq_nonneg (π-3.14)]
  rw [div_pow, neg_div, neg_lt_neg_iff]
  apply (div_lt_div_iff₀ (mul_pos p d) (sq_pos_of_pos d)).2
  have hs : 6 * log 4 * ((m:ℝ)+1) < π^2 * m := by nlinarith [mul_lt_mul_of_pos_right hl d, mul_lt_mul_of_pos_right hp p]
  nlinarith [mul_lt_mul_of_pos_right hs d]

theorem OMA.solution : type_of% @OMA.S_mo_275775.main := by
  refine ⟨?_, asymp⟩
  intro m hm
  by_cases h : 6 ≤ m
  · have hh := large m h
    exact ⟨hh.le, ⟨fun e => (hh.ne e).elim, by omega⟩⟩
  have hm' : m ≤ 5 := by omega
  interval_cases m
  · norm_num [berahaNext,power,charge]
  · norm_num [berahaNext,power,charge,← sqrt_eq_rpow,div_pow]
  · exact ⟨small4.le, by simpa using small4.ne⟩
  · exact ⟨small5.le, by simpa using small5.ne⟩
