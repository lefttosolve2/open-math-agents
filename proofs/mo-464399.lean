import OMAStatements.S_mo_464399

open OMA.S_mo_464399
open Set MeasureTheory Real
open scoped ENNReal

namespace OMA.P_mo_464399

noncomputable def p (z : ℂ) : ℂ :=
  ((10^50 : ℝ) : ℂ) + ((10^30 : ℝ) : ℂ) * z +
  ((10^40 : ℝ) : ℂ) * z^2 + ((10^46 : ℝ) : ℂ) * z^3 +
  ((10^48 : ℝ) : ℂ) * z^4

noncomputable def g (z : ℂ) : ℂ := z * Complex.exp (p z)
noncomputable def f (z : ℂ) : ℝ := Real.posLog ‖g z‖

lemma dp : Differentiable ℂ p := by unfold p; fun_prop
lemma dg : Differentiable ℂ g := by unfold g; exact differentiable_id.mul (Complex.differentiable_exp.comp dp)
lemma cf : Continuous f := Real.continuous_posLog.comp dg.continuous.norm
lemma f0 : f 0 = 0 := by simp [f, g]

lemma f_formula (z : ℂ) (hz : z ≠ 0) :
    f z = max 0 (Real.log ‖z‖ + (p z).re) := by
  unfold f g Real.posLog
  rw [norm_mul, Complex.norm_exp, Real.log_mul (norm_ne_zero_iff.mpr hz) (Real.exp_ne_zero _), Real.log_exp]

lemma submean : ContinuousSubharmonic f := by
  refine ⟨cf, fun z => ?_⟩
  by_cases hz : z = 0
  · refine ⟨1, by norm_num, fun r hr hr' => ?_⟩
    rw [hz, f0]
    exact circleAverage_nonneg_of_nonneg (fun x _ => Real.posLog_nonneg)
  · refine ⟨‖z‖, norm_pos_iff.mpr hz, fun r hr hr' => ?_⟩
    have ha : AnalyticOnNhd ℂ g (Metric.closedBall z |r|) := fun x _ => dg.analyticAt x
    have hn : ∀ x ∈ Metric.closedBall z |r|, g x ≠ 0 := by
      intro x hx
      have hxn : x ≠ 0 := by
        intro he
        subst x
        simpa [Metric.mem_closedBall, dist_zero_left, abs_of_pos hr, not_le.mpr hr'] using hx
      exact mul_ne_zero hxn (Complex.exp_ne_zero _)
    by_cases hf : f z = 0
    · rw [hf]
      exact circleAverage_nonneg_of_nonneg (fun x _ => Real.posLog_nonneg)
    · have hg : f z = Real.log ‖g z‖ := by
        unfold f Real.posLog at *
        exact max_eq_right (by grind)
      rw [hg, ← ha.circleAverage_log_norm_of_ne_zero hn]
      apply circleAverage_mono (ha.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm cf.continuousOn.circleIntegrable'
      exact fun x _ => le_max_right _ _

lemma re_bound (z : ℂ) (hz : ‖z‖ ≤ 1) (n : ℕ) :
    -(1:ℝ) ≤ (z^n).re ∧ (z^n).re ≤ 1 := by
  have h : ‖z^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  exact abs_le.mp ((Complex.abs_re_le_norm (z^n)).trans h)

lemma p_bound (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (10^50 : ℝ) - 2 * 10^48 ≤ (p z).re ∧ (p z).re ≤ (10^50 : ℝ) + 2 * 10^48 := by
  have h1 := re_bound z hz 1
  have h2 := re_bound z hz 2
  have h3 := re_bound z hz 3
  have h4 := re_bound z hz 4
  simp only [pow_one] at h1
  simp only [p, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  norm_num at *
  constructor <;> linarith

lemma p_rad (θ r : ℝ) :
    (p (circleMap 0 r θ)).re =
      10^50 + 10^30*r*(circleMap 0 1 θ).re +
      10^40*r^2*((circleMap 0 1 θ)^2).re +
      10^46*r^3*((circleMap 0 1 θ)^3).re +
      10^48*r^4*((circleMap 0 1 θ)^4).re := by
  have he : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by simp [circleMap_zero]
  rw [he]
  simp only [p, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, mul_pow, ← Complex.ofReal_pow]
  ring

lemma direction (w : ℂ) (hw : ‖w‖ = 1) :
    (1/25 : ℝ) ≤ w.re ∨ (1/25 : ℝ) ≤ (w^2).re ∨
    (1/25 : ℝ) ≤ (w^3).re ∨ (1/25 : ℝ) ≤ (w^4).re := by
  have hs : w.re^2 + w.im^2 = 1 := by
    have h := Complex.normSq_eq_norm_sq w
    rw [hw, Complex.normSq_apply] at h
    nlinarith
  have h2 : (w^2).re = 2*w.re^2-1 := by
    rw [pow_two, Complex.mul_re]; nlinarith
  have h3 : (w^3).re = w.re*(4*w.re^2-3) := by
    rw [pow_succ, Complex.mul_re, pow_two, Complex.mul_re, Complex.mul_im]
    linear_combination -3 * w.re * hs
  have h4 : (w^4).re = 8*w.re^4-8*w.re^2+1 := by
    have hi : (w^2).im = 2*w.re*w.im := by rw [pow_two, Complex.mul_im]; ring
    rw [show (4:ℕ)=2*2 by decide, pow_mul, pow_two (w^2), Complex.mul_re, h2, hi]
    linear_combination (-4*w.re^2) * hs
  by_cases hx : (1/25:ℝ) ≤ w.re
  · exact Or.inl hx
  right
  by_cases hxx : w.re ≤ -(4/5:ℝ)
  · left
    rw [h2]
    nlinarith [sq_nonneg (w.re + 4/5)]
  right
  by_cases hxxx : w.re ≤ -(1/10:ℝ)
  · left
    rw [h3]
    have hsq : w.re^2 ≤ (16/25:ℝ) := by nlinarith [mul_nonneg (show 0 ≤ w.re+4/5 by linarith) (show 0 ≤ 4/5-w.re by linarith)]
    have hm := mul_le_mul (show (1/10:ℝ) ≤ -w.re by linarith)
      (show (11/25:ℝ) ≤ 3-4*w.re^2 by linarith) (by norm_num) (by linarith)
    nlinarith
  · right
    rw [h4]
    have hsq : w.re^2 ≤ (1/100:ℝ) := by nlinarith [mul_nonneg (show 0 ≤ w.re+1/10 by linarith) (show 0 ≤ 1/10-w.re by linarith)]
    nlinarith [sq_nonneg (w.re^2)]

lemma peak (θ : ℝ) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (10^50 : ℝ) + 1 ≤ radial f θ r := by
  let w := circleMap 0 1 θ
  have hw : ‖w‖ = 1 := by simp [w]
  have b1 := re_bound w hw.le 1
  have b2 := re_bound w hw.le 2
  have b3 := re_bound w hw.le 3
  have b4 := re_bound w hw.le 4
  simp only [pow_one] at b1
  have finish (r : ℝ) (hr : 0 < r) (hr' : r < 1)
      (hp : (10^50:ℝ) + r⁻¹ ≤ (p (circleMap 0 r θ)).re) :
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (10^50 : ℝ) + 1 ≤ radial f θ r := by
    refine ⟨r, hr, hr', ?_⟩
    rw [radial, f_formula _ (circleMap_ne_center hr.ne'), norm_circleMap_zero, abs_of_pos hr]
    exact le_trans (by linarith [Real.one_sub_inv_le_log_of_pos hr]) (le_max_right _ _)
  rcases direction w hw with h|h|h|h
  · apply finish (1/10^12) (by norm_num) (by norm_num)
    rw [p_rad]
    change _ ≤ 10^50 + 10^30*(1/10^12)*w.re + 10^40*(1/10^12)^2*(w^2).re + 10^46*(1/10^12)^3*(w^3).re + 10^48*(1/10^12)^4*(w^4).re
    norm_num at *; linarith
  · apply finish (1/10^8) (by norm_num) (by norm_num)
    rw [p_rad]
    change _ ≤ 10^50 + 10^30*(1/10^8)*w.re + 10^40*(1/10^8)^2*(w^2).re + 10^46*(1/10^8)^3*(w^3).re + 10^48*(1/10^8)^4*(w^4).re
    norm_num at *; linarith
  · apply finish (1/10^4) (by norm_num) (by norm_num)
    rw [p_rad]
    change _ ≤ 10^50 + 10^30*(1/10^4)*w.re + 10^40*(1/10^4)^2*(w^2).re + 10^46*(1/10^4)^3*(w^3).re + 10^48*(1/10^4)^4*(w^4).re
    norm_num at *; linarith
  · apply finish (1/2) (by norm_num) (by norm_num)
    rw [p_rad]
    change _ ≤ 10^50 + 10^30*(1/2)*w.re + 10^40*(1/2)^2*(w^2).re + 10^46*(1/2)^3*(w^3).re + 10^48*(1/2)^4*(w^4).re
    norm_num at *; linarith

lemma count_one (θ : ℝ) : count (radial f θ) (10^50+1) = 1 := by
  have hc : HasUpcrossings (radial f θ) (10^50+1) 1 := by
    obtain ⟨r, hr, hr', hp⟩ := peak θ
    refine ⟨fun i => if i = 0 then 0 else r, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      have hi' : i = 0 := by simp at hi hj; omega
      have hj' : j = 1 := by simp at hi hj; omega
      simpa [hi', hj'] using hr
    · intro i hi
      by_cases h : i = 0 <;> simp [h, hr.le, hr']
    · intro i hi
      have : i = 0 := by omega
      subst i
      simpa [radial, f0] using hp
  apply le_antisymm
  · apply iSup_le
    intro n
    apply iSup_le
    rintro ⟨u, hu, hm, hp⟩
    suffices n ≤ 1 by exact_mod_cast this
    by_contra! hn
    have h12 : u 1 < u 2 := hu (by simp; omega) (by simp; omega) (by decide)
    have h0 := hm 0 (by omega)
    have h1 := hm 1 (by omega)
    have h2 := hm 2 (by omega)
    have hu1 : 0 < u 1 := lt_of_le_of_lt h0.1 (hu (by simp; omega) (by simp; omega) (by decide))
    have hu2 : 0 < u 2 := hu1.trans h12
    have hb1 := p_bound (circleMap 0 (u 1) θ) (by simpa [abs_of_pos hu1] using h1.2.le)
    have hb2 := p_bound (circleMap 0 (u 2) θ) (by simpa [abs_of_pos hu2] using h2.2.le)
    have hp1 : (10^50:ℝ)+1 ≤ radial f θ (u 1) := (hp 0 (by omega)).2
    have hp2 : radial f θ (u 2) = 0 := (hp 1 (by omega)).1
    rw [radial, f_formula _ (circleMap_ne_center hu1.ne'), norm_circleMap_zero, abs_of_pos hu1] at hp1
    rw [radial, f_formula _ (circleMap_ne_center hu2.ne'), norm_circleMap_zero, abs_of_pos hu2] at hp2
    have hl := Real.log_le_log hu1 h12.le
    have hA : (10^50:ℝ)+1 ≤ Real.log (u 1) + (p (circleMap 0 (u 1) θ)).re := by
      rcases le_max_iff.mp hp1 with h|h
      · norm_num at h
      · exact h
    have hB := le_trans (le_max_right 0 (Real.log (u 2) + (p (circleMap 0 (u 2) θ)).re)) hp2.le
    norm_num at *; linarith
  · exact le_iSup_of_le 1 (le_iSup_of_le hc (by simp))

lemma avg : circleAverage f 0 1 = 10^50 := by
  rw [circleAverage_congr_sphere (f₂ := fun z => (p z).re)]
  · rw [show (fun z => (p z).re) = Complex.reCLM ∘ p by rfl, Complex.reCLM.circleAverage_comp_comm,
      dp.diffContOnCl.circleAverage]
    norm_num [p]
    exact dp.continuous.continuousOn.circleIntegrable'
  · intro z hz
    have hnorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := by intro hh; simp [hh] at hnorm
    rw [f_formula z hz0, hnorm, Real.log_one, zero_add, max_eq_right]
    have := (p_bound z hnorm.le).1
    norm_num at *; linarith

lemma sum_cross (g : ℝ → ℝ) (l : ℝ) (u : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, g (u (2*i)) = 0 ∧ l ≤ g (u (2*i+1))) :
    ENNReal.ofReal l * (n : ℝ≥0∞) ≤ ∑ j ∈ Finset.range (2*n-1), edist (g (u (j+1))) (g (u j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := h n (by omega)
    have hb : ENNReal.ofReal l ≤ edist (g (u (2*n+1))) (g (u (2*n))) := by
      rw [edist_dist, Real.dist_eq, hh.1, sub_zero]
      exact ENNReal.ofReal_le_ofReal (hh.2.trans (le_abs_self _))
    cases n with
    | zero => simpa using hb
    | succ m =>
      have ih' := ih (fun i hi => h i (by omega))
      rw [show 2*(m+1+1)-1 = (2*(m+1)-1)+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [Nat.cast_succ, mul_add, mul_one]
      apply add_le_add (ih'.trans (le_add_right le_rfl))
      rw [show 2*(m+1)-1+1 = 2*(m+1) by omega]
      exact hb

lemma var_bound (g : ℝ → ℝ) (l : ℝ) :
    ENNReal.ofReal l * count g l ≤ eVariationOn g (Icc 0 1) := by
  simp only [count, ENNReal.mul_iSup]
  refine iSup_le (fun n => iSup_le (fun hn => ?_))
  obtain ⟨u, hu, hm, hp⟩ := hn
  by_cases h : n = 0
  · simp [h]
  apply (sum_cross g l u n hp).trans
  apply eVariationOn.sum_le_of_monotoneOn_Iic
  · exact (hu.mono (by intro i hi; simp at hi ⊢; omega)).monotoneOn
  · intro i hi
    exact ⟨(hm i (by omega)).1, (hm i (by omega)).2.le⟩

end OMA.P_mo_464399

open OMA.P_mo_464399

theorem OMA.solution : type_of% @OMA.S_mo_464399.main := by
  constructor
  · refine ⟨f, 10^50+1, submean, fun _ => Real.posLog_nonneg, by positivity, count_one, ?_⟩
    simp_rw [count_one]
    rw [avg, lintegral_const, angularMeasure, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, one_mul,
      ← ENNReal.ofReal_mul (show 0 ≤ (10^50+1:ℝ) by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    nlinarith [Real.pi_pos]
  · intro f l hl
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun θ => var_bound (radial f θ) l
