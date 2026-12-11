import OMAStatements.S_mo_188257
import Mathlib

-- Problem: mo-188257
-- Upstream: https://mathoverflow.net/questions/188257
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_188257

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable def a (n : ℕ) := Real.exp (-(n : ℝ) - 2)
noncomputable def w (n : ℕ) := Real.exp (-(n : ℝ)^2 - n - 4)
noncomputable def H (n : ℕ) := Real.exp ((n : ℝ)^2)

lemma a_pos (n : ℕ) : 0 < a n := Real.exp_pos _
lemma w_pos (n : ℕ) : 0 < w n := Real.exp_pos _
lemma H_pos (n : ℕ) : 0 < H n := Real.exp_pos _

lemma w_small (n : ℕ) : 3 * w n ≤ a n := by
  have h : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  calc
    3 * w n ≤ Real.exp 2 * w n := mul_le_mul_of_nonneg_right h (w_pos n).le
    _ ≤ a n := by
      rw [w, a, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [sq_nonneg (n : ℝ)]

lemma a_small (n : ℕ) : 2 * a n ≤ 1 := by
  have h : 2 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  calc
    2 * a n ≤ Real.exp 2 * a n := mul_le_mul_of_nonneg_right h (a_pos n).le
    _ ≤ 1 := by
      rw [a, ← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) n]

lemma a_lim : Tendsto a atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => -(n : ℝ) - 2) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) (-b)] with n hn
    linarith
  exact Real.tendsto_exp_atBot.comp h

noncomputable def bump (n : ℕ) (x : ℝ) :=
  H n * max 0 (min 1 (min ((x - a n) / w n) ((a n + 3 * w n - x) / w n)))

lemma bump_cont (n : ℕ) : Continuous (bump n) := by
  unfold bump
  fun_prop

lemma bump_nonneg (n : ℕ) (x : ℝ) : 0 ≤ bump n x :=
  mul_nonneg (H_pos n).le (le_max_left ..)

lemma bump_le (n : ℕ) (x : ℝ) : bump n x ≤ H n := by
  unfold bump
  nth_rw 2 [← mul_one (H n)]
  exact mul_le_mul_of_nonneg_left (max_le (by norm_num) (min_le_left ..)) (H_pos n).le

lemma bump_zero (n : ℕ) (x : ℝ) (hx : x ∉ Icc (a n) (a n + 3 * w n)) :
    bump n x = 0 := by
  have h : x < a n ∨ a n + 3 * w n < x := by
    simpa only [mem_Icc, not_and_or, not_le] using hx
  unfold bump
  rw [max_eq_left, mul_zero]
  rcases h with h | h
  · exact (min_le_right ..).trans ((min_le_left ..).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (w_pos n).le))
  · exact (min_le_right ..).trans ((min_le_right ..).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (w_pos n).le))

lemma bump_plateau (n : ℕ) (x : ℝ) (hx : x ∈ Icc (a n + w n) (a n + 2 * w n)) :
    bump n x = H n := by
  have h₁ : 1 ≤ (x - a n) / w n := by
    apply (le_div_iff₀ (w_pos n)).2
    linarith [hx.1]
  have h₂ : 1 ≤ (a n + 3 * w n - x) / w n := by
    apply (le_div_iff₀ (w_pos n)).2
    linarith [hx.2]
  unfold bump
  rw [min_eq_left (le_min h₁ h₂), max_eq_right (by norm_num : (0 : ℝ) ≤ 1), mul_one]

lemma bump_int (n : ℕ) : Integrable (bump n) volume := by
  apply (bump_cont n).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro x hx
  by_contra h
  exact hx (bump_zero n x h)

lemma bump_integral_bound (n : ℕ) : (∫ x, bump n x) ≤ 3 * Real.exp (-(n : ℝ) - 4) := by
  have heq : (Icc (a n) (a n + 3 * w n)).indicator (bump n) = bump n := by
    funext x
    by_cases hx : x ∈ Icc (a n) (a n + 3 * w n)
    · simp [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, bump_zero n x hx]
  calc
    (∫ x, bump n x) = ∫ x in Icc (a n) (a n + 3 * w n), bump n x := by
      rw [← integral_indicator measurableSet_Icc, heq]
    _ ≤ ∫ _ in Icc (a n) (a n + 3 * w n), H n :=
      setIntegral_mono_on (bump_int n).integrableOn (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc
        (fun x _ => bump_le n x)
    _ = 3 * Real.exp (-(n : ℝ) - 4) := by
      rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
      have he : a n + 3 * w n - a n = 3 * w n := by ring
      rw [he, max_eq_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (w_pos n).le), mul_assoc, w, H, ← Real.exp_add]
      congr 2
      ring

lemma bump_eventually_zero (x : ℝ) (hx : x ≠ 0) :
    ∃ N : ℕ, ∀ y : ℝ, dist y x < |x| / 2 → ∀ n ≥ N, bump n y = 0 := by
  have hp : 0 < |x| / 4 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 a_lim).2 _ hp)
  refine ⟨N, fun y hy n hn => bump_zero n y ?_⟩
  intro hs
  have hy₀ : 0 ≤ y := (a_pos n).le.trans hs.1
  have hy₁ : y ≤ 2 * a n := by linarith [hs.2, w_small n]
  have hny := hN n hn
  rw [Real.dist_eq] at hy
  have := abs_sub_abs_le_abs_sub x y
  rw [abs_of_nonneg hy₀, abs_sub_comm] at this
  linarith

lemma bump_sum (x : ℝ) : Summable (fun n => bump n x) := by
  by_cases hx : x = 0
  · subst x
    have h : ∀ n, bump n 0 = 0 := fun n => bump_zero n 0
      (fun hm => (not_le_of_gt (a_pos n)) hm.1)
    simp [h]
  · obtain ⟨N, hN⟩ := bump_eventually_zero x hx
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    exact hN x (by simpa using (show 0 < |x| / 2 by positivity)) n
      (by simpa only [Finset.mem_range, not_lt] using hn)

noncomputable def g (x : ℝ) := ∑' n, bump n x

lemma g_nonneg (x : ℝ) : 0 ≤ g x := tsum_nonneg (fun n => bump_nonneg n x)

lemma g_ge (n : ℕ) (x : ℝ) : bump n x ≤ g x :=
  (bump_sum x).le_tsum n (fun j _ => bump_nonneg j x)

lemma g_cont (x : ℝ) (hx : x ≠ 0) : ContinuousAt g x := by
  obtain ⟨N, hN⟩ := bump_eventually_zero x hx
  apply (continuous_finsetSum (Finset.range N) (fun n _ => bump_cont n)).continuousAt.congr
  apply Metric.eventually_nhds_iff.2
  refine ⟨|x| / 2, by positivity, fun y hy => ?_⟩
  symm
  exact tsum_eq_sum (fun n hn => hN y hy n (by simpa only [Finset.mem_range, not_lt] using hn))

lemma g_meas : Measurable g := Measurable.tsum (fun n => (bump_cont n).measurable)

lemma g_int : Integrable g volume := by
  apply (lintegral_ofReal_ne_top_iff_integrable g_meas.aestronglyMeasurable
    (ae_of_all _ g_nonneg)).1
  have h : ∀ x, ENNReal.ofReal (g x) = ∑' n, ENNReal.ofReal (bump n x) :=
    fun x => ENNReal.ofReal_tsum_of_nonneg (fun n => bump_nonneg n x) (bump_sum x)
  simp_rw [h]
  rw [lintegral_tsum (fun n => ((bump_cont n).measurable.ennreal_ofReal).aemeasurable)]
  have hsum : Summable (fun n : ℕ => 3 * Real.exp (-(n : ℝ) - 4)) := by
    simp_rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
    exact (Real.summable_exp_neg_nat.mul_left 3).mul_right _
  have hle : (∑' n, ∫⁻ x, ENNReal.ofReal (bump n x)) ≤
      ∑' n : ℕ, ENNReal.ofReal (3 * Real.exp (-(n : ℝ) - 4)) := by
    apply ENNReal.tsum_le_tsum
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (bump_int n) (ae_of_all _ (bump_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (bump_integral_bound n)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

lemma g_zero (x : ℝ) (hx : x ∉ Icc 0 1) : g x = 0 := by
  have h : ∀ n, bump n x = 0 := by
    intro n
    apply bump_zero
    intro hm
    apply hx
    exact ⟨(a_pos n).le.trans hm.1, by linarith [hm.2, w_small n, a_small n]⟩
  simp [g, h]

noncomputable def f (x : ℝ) := x^2 * g x

lemma f_nonneg (x : ℝ) : 0 ≤ f x := mul_nonneg (sq_nonneg x) (g_nonneg x)

lemma f_zero : f 0 = 0 := by simp [f]

lemma f_int : Integrable f volume := by
  apply g_int.mono' ((measurable_id.pow_const 2).mul g_meas).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖f x‖ ≤ g x
  rw [Real.norm_eq_abs, abs_of_nonneg (f_nonneg x)]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · unfold f
    exact mul_le_of_le_one_left (g_nonneg x) (by nlinarith [hx.1, hx.2, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
  · simp [f, g_zero x hx]


lemma point_cont {F : ℝ → ℝ} (hi : Integrable F volume) (x : ℝ)
    (hc : ContinuousAt F x) : OMA.S_mo_188257.IsLebesguePoint F x := by
  unfold OMA.S_mo_188257.IsLebesguePoint
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by positivity)
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), he] with r hr hrd
  have hrp : 0 < r := hr
  have hnon : 0 ≤ ∫ t in Ioo (x - r) (x + r), |F t - F x| :=
    integral_nonneg (fun t => abs_nonneg _)
  have hi' : IntegrableOn (fun t => |F t - F x|) (Ioo (x - r) (x + r)) volume :=
    (hi.integrableOn.sub (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))).abs
  have hb : (∫ t in Ioo (x - r) (x + r), |F t - F x|) ≤ 2 * r * (ε / 2) := by
    calc
      _ ≤ ∫ _ in Ioo (x - r) (x + r), ε / 2 :=
        setIntegral_mono_on hi' (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo (fun t ht => by
            have hdist : dist t x < δ := by
              rw [Real.dist_eq, abs_lt]
              constructor <;> linarith [ht.1, ht.2]
            exact (by simpa only [Real.dist_eq] using (h hdist).le))
      _ = _ := by
        rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
        have : x + r - (x - r) = 2 * r := by ring
        rw [this, max_eq_left (by positivity : 0 ≤ 2 * r)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hnon)]
  calc
    _ ≤ (2 * r)⁻¹ * (2 * r * (ε / 2)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

lemma point_zero : OMA.S_mo_188257.IsLebesguePoint f 0 := by
  unfold OMA.S_mo_188257.IsLebesguePoint
  simp only [zero_sub, zero_add, f_zero, sub_zero, abs_of_nonneg (f_nonneg _)]
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  apply squeeze_zero' (g := fun r : ℝ => r / 2 * ∫ x, g x)
  · filter_upwards [hr] with r h
    exact mul_nonneg (by positivity) (integral_nonneg f_nonneg)
  · filter_upwards [hr] with r h
    have hbound : (∫ x in Ioo (-r) r, f x) ≤ r^2 * ∫ x, g x := by
      calc
        _ ≤ ∫ x in Ioo (-r) r, r^2 * g x := by
          apply setIntegral_mono_on f_int.integrableOn
            ((g_int.const_mul _).integrableOn) measurableSet_Ioo
          intro x hx
          unfold f
          apply mul_le_mul_of_nonneg_right _ (g_nonneg x)
          have hh : |x| ≤ r := abs_le.2 ⟨hx.1.le, hx.2.le⟩
          nlinarith [sq_abs x, mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ r + |x| by positivity)]
        _ ≤ _ := by
          rw [integral_const_mul]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
          exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ g_nonneg) g_int
    calc
      _ ≤ (2 * r)⁻¹ * (r^2 * ∫ x, g x) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by field_simp
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    have hc : Continuous (fun r : ℝ => r / 2 * ∫ x, g x) := by fun_prop
    have h := hc.continuousAt (x := 0)
    change Tendsto (fun r : ℝ => r / 2 * ∫ x, g x) (𝓝 0) (𝓝 (0 / 2 * ∫ x, g x)) at h
    simpa only [zero_div, zero_mul] using h

lemma f_plateau_lower (n : ℕ) (x : ℝ) (hx : x ∈ Icc (a n + w n) (a n + 2 * w n)) :
    Real.exp ((n : ℝ)^2 - 2 * n - 4) ≤ f x := by
  have hxa : a n ≤ x := by linarith [hx.1, w_pos n]
  have h : (a n)^2 * H n ≤ f x := by
    unfold f
    apply mul_le_mul _ _ (H_pos n).le (sq_nonneg x)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hxa) (show 0 ≤ x + a n by linarith [a_pos n])]
    · rw [← bump_plateau n x hx]
      exact g_ge n x
  convert h using 1
  unfold a H
  simp only [pow_two, ← Real.exp_add]
  congr 1
  ring

lemma no_Lp (p : ℝ) (hp : 1 < p) :
    ¬ IntegrableOn (fun x => |f x| ^ p) (Icc 0 1) volume := by
  intro hi
  let C := ∫ x in Icc (0 : ℝ) 1, |f x| ^ p
  have hb (n : ℕ) :
      Real.exp ((p-1)*(n : ℝ)^2 - (2*p+1)*n - 4*p - 4) ≤ C := by
    let s := Icc (a n + w n) (a n + 2 * w n)
    have hs : s ⊆ Icc 0 1 := by
      intro x hx
      exact ⟨by linarith [hx.1, a_pos n, w_pos n],
        by linarith [hx.2, w_small n, a_small n, w_pos n]⟩
    have hC : ∫ x in s, |f x| ^ p ≤ C := by
      exact setIntegral_mono_set hi (ae_of_all _ (fun x => Real.rpow_nonneg (abs_nonneg _) _))
        (ae_of_all _ hs)
    have hL : ∫ _ in s, (Real.exp ((n : ℝ)^2 - 2*n - 4)) ^ p ≤ ∫ x in s, |f x| ^ p := by
      apply setIntegral_mono_on (integrableOn_const (by dsimp [s]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        (hi.mono_set hs) measurableSet_Icc
      intro x hx
      rw [abs_of_nonneg (f_nonneg x)]
      exact Real.rpow_le_rpow (Real.exp_pos _).le (f_plateau_lower n x hx) (by linarith)
    have he : (∫ _ in s, (Real.exp ((n : ℝ)^2 - 2*n - 4)) ^ p) =
        Real.exp ((p-1)*(n : ℝ)^2 - (2*p+1)*n - 4*p - 4) := by
      rw [setIntegral_const, smul_eq_mul]
      dsimp [s]
      rw [Real.volume_real_Icc]
      have h : a n + 2 * w n - (a n + w n) = w n := by ring
      rw [h, max_eq_left (w_pos n).le, ← Real.exp_mul, w, ← Real.exp_add]
      congr 1
      ring
    exact he ▸ hL.trans hC
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((2*p+2)/(p-1)) (C + 4*p + 5))
  have hn₁ : (2*p+2)/(p-1) < (n : ℝ) := (le_max_left ..).trans_lt hn
  have hn₂ : C + 4*p + 5 < (n : ℝ) := (le_max_right ..).trans_lt hn
  have hmul : 2*p+2 < (n : ℝ) * (p-1) := (div_lt_iff₀ (by linarith : 0 < p-1)).1 hn₁
  have hN : (n : ℝ) ≤ (p-1)*(n : ℝ)^2 - (2*p+1)*n := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmul.le) (Nat.cast_nonneg (α := ℝ) n)]
  linarith [Real.add_one_le_exp ((p-1)*(n : ℝ)^2 - (2*p+1)*n - 4*p - 4), hb n]

end OMA.Aux_mo_188257

open MeasureTheory Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_188257.main := by
  open OMA.Aux_mo_188257 in
  refine ⟨f, f_int, ?_, ?_, no_Lp⟩
  · intro x
    by_cases hx : x = 0
    · subst x
      exact point_zero
    · exact point_cont f_int x ((continuous_id.pow 2).continuousAt.mul (g_cont x hx))
  · intro hc
    apply no_Lp 2 (by norm_num)
    apply ContinuousOn.integrableOn_compact (μ := volume) (K := Icc 0 1) isCompact_Icc
    have h : Continuous (fun x => |f x| ^ (2 : ℕ)) := hc.abs.pow 2
    simpa only [Real.rpow_two] using h.continuousOn (s := Icc (0 : ℝ) 1)
