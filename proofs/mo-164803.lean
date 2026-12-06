import OMAStatements.S_mo_164803
import Mathlib

namespace OMA.Aux_mo_164803
open Filter Asymptotics MeasureTheory OMA.S_mo_164803

noncomputable def Sf (t : ℝ) : ℝ := Real.log t + 1 + t ^ (-(1 / 4 : ℝ))

lemma Sf_cont : ContinuousOn Sf (Set.Ioi 0) := by
  unfold Sf
  refine ContinuousOn.add (ContinuousOn.add ?_ continuousOn_const) ?_
  · exact Real.continuousOn_log.mono (fun t ht => ne_of_gt ht)
  · exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (ne_of_gt ht))

lemma sub_pos' (x t : ℝ) (hx : 3 ≤ x) (ht : t ∈ Set.uIcc 3 x) : 0 < t ∧ 0 < 1 + Real.log x - Real.log t := by
  rw [Set.uIcc_of_le hx] at ht
  have h0 : 0 < t := by linarith [ht.1]
  refine ⟨h0, ?_⟩
  have := Real.log_le_log h0 ht.2
  have h1 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  linarith

lemma cont_aux (x : ℝ) (hx : 3 ≤ x) (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Ioi 0)) :
    ContinuousOn (fun t => g t / (t * (1 + Real.log x - Real.log t))) (Set.uIcc 3 x) := by
  have hsub : Set.uIcc 3 x ⊆ Set.Ioi 0 := fun t ht => (sub_pos' x t hx ht).1
  refine ContinuousOn.div (hg.mono hsub) ?_ ?_
  · refine ContinuousOn.mul continuousOn_id (ContinuousOn.sub continuousOn_const ?_)
    exact Real.continuousOn_log.mono (fun t ht => ne_of_gt (hsub ht))
  · intro t ht
    have := sub_pos' x t hx ht
    exact ne_of_gt (mul_pos this.1 this.2)

lemma key (x : ℝ) (hx : 3 ≤ x) :
    I Sf x - claimed 1 1 x =
      ∫ t in (3 : ℝ)..x, t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
  have h1 : IntervalIntegrable (fun t : ℝ => 1 / t) volume 3 x := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div continuousOn_const continuousOn_id ?_
    intro t ht; exact ne_of_gt (sub_pos' x t hx ht).1
  have h2 : IntervalIntegrable (fun t : ℝ => 1 / (t * (1 + Real.log x - Real.log t))) volume 3 x :=
    (cont_aux x hx (fun _ => 1) continuousOn_const).intervalIntegrable
  have h3 : IntervalIntegrable (fun t : ℝ => Sf t / (t * (1 + Real.log x - Real.log t))) volume 3 x :=
    (cont_aux x hx Sf Sf_cont).intervalIntegrable
  have hc : claimed 1 1 x = ∫ t in (3 : ℝ)..x, (-1 * (1 / t) +
      (1 * Real.log x + 1 + 1) * (1 / (t * (1 + Real.log x - Real.log t)))) := by
    rw [intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [hc]
  unfold I
  rw [← intervalIntegral.integral_sub h3 ((h1.const_mul _).add (h2.const_mul _))]
  apply intervalIntegral.integral_congr
  intro t ht
  have := sub_pos' x t hx ht
  have h0 : t ≠ 0 := ne_of_gt this.1
  have hd : 1 + Real.log x - Real.log t ≠ 0 := ne_of_gt this.2
  simp only [Sf]
  field_simp
  ring

lemma lower (x : ℝ) (hx : 4 ≤ x) :
    1 / (16 * (1 + Real.log x)) ≤
      ∫ t in (3 : ℝ)..x, t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
  have hx3 : 3 ≤ x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hint : IntervalIntegrable
      (fun t : ℝ => t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t))) volume 3 x := by
    apply (cont_aux x hx3 (fun t => t ^ (-(1 / 4 : ℝ))) _).intervalIntegrable
    exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (ne_of_gt ht))
  have hnn : ∀ t ∈ Set.Ioc (3 : ℝ) x, 0 ≤ t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
    intro t ht
    have := sub_pos' x t hx3 (by rw [Set.uIcc_of_le hx3]; exact Set.Ioc_subset_Icc_self ht)
    exact div_nonneg (Real.rpow_nonneg this.1.le _) (mul_pos this.1 this.2).le
  have hmono := intervalIntegral.integral_mono_interval (μ := volume) (a := 3) (b := 4) (c := 3) (d := x)
    le_rfl (by norm_num) hx (ae_restrict_of_forall_mem measurableSet_Ioc hnn) hint
  refine le_trans ?_ hmono
  have hle : ∀ t ∈ Set.Icc (3 : ℝ) 4,
      1 / (16 * (1 + Real.log x)) ≤ t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
    intro t ht
    have h0 : 0 < t := by linarith [ht.1]
    have hlt : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
    have hd : 0 < 1 + Real.log x - Real.log t := (sub_pos' x t hx3 (by rw [Set.uIcc_of_le hx3]; exact ⟨ht.1, by linarith [ht.2]⟩)).2
    have hp : t ^ (1 / 4 : ℝ) ≤ 4 := by
      have : t ^ (1 / 4 : ℝ) ≤ t ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (by norm_num)
      rw [Real.rpow_one] at this; linarith [ht.2]
    have hp0 : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h0 _
    have he : 1 / 4 ≤ t ^ (-(1 / 4 : ℝ)) := by
      have h4 : (4:ℝ)⁻¹ ≤ (t ^ (1 / 4 : ℝ))⁻¹ := inv_anti₀ hp0 hp
      rw [Real.rpow_neg h0.le]; linarith [h4]
    rw [div_le_div_iff₀ (by positivity) (mul_pos h0 hd)]
    have hd' : 1 + Real.log x - Real.log t ≤ 1 + Real.log x := by linarith
    have : t * (1 + Real.log x - Real.log t) ≤ 4 * (1 + Real.log x) := by
      apply mul_le_mul (by linarith [ht.2]) hd' hd.le (by norm_num)
    nlinarith
  have := intervalIntegral.integral_mono_on (a := 3) (b := 4) (by norm_num)
    (intervalIntegrable_const (c := 1 / (16 * (1 + Real.log x))))
    (hint.mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (3:ℝ) ≤ 4), Set.uIcc_of_le hx3]
      exact Set.Icc_subset_Icc le_rfl hx)) hle
  have h2 : ∫ _ in (3 : ℝ)..4, 1 / (16 * (1 + Real.log x)) = 1 / (16 * (1 + Real.log x)) := by
    rw [intervalIntegral.integral_const]; norm_num
  exact h2.symm.le.trans this

end OMA.Aux_mo_164803

open OMA.Aux_mo_164803 OMA.S_mo_164803 Filter Asymptotics in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164803.main) := by
  intro h
  have hS : ∀ x : ℝ, 3 ≤ x → IntervalIntegrable Sf MeasureTheory.volume 3 x := by
    intro x hx
    apply ContinuousOn.intervalIntegrable
    exact Sf_cont.mono (fun t ht => (sub_pos' x t hx ht).1)
  have hC : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → |Sf t - (1 * Real.log t + 1)| ≤ C * t ^ (-(1 / 4 : ℝ)) := by
    refine ⟨1, fun t ht => ?_⟩
    have h0 : 0 < t := by linarith
    have : Sf t - (1 * Real.log t + 1) = t ^ (-(1 / 4 : ℝ)) := by simp [Sf]
    rw [this, abs_of_nonneg (Real.rpow_nonneg h0.le _)]; simp
  have hO := h 1 1 one_pos one_pos Sf hS hC
  obtain ⟨K, hK⟩ := hO.bound
  have hev : ∀ᶠ x : ℝ in atTop, 4 ≤ x ∧ 144 * |K| + 1 ≤ x ^ (1 / 8 : ℝ) ∧
      ‖I Sf x - claimed 1 1 x‖ ≤ K * ‖x ^ (-(1 / 4 : ℝ))‖ :=
    (eventually_ge_atTop 4).and
      (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 8)).eventually_ge_atTop _).and hK)
  obtain ⟨x, hx4, hy, hb⟩ := hev.exists
  have hx0 : 0 < x := by linarith
  have hl := lower x hx4
  rw [← key x (by linarith)] at hl
  have hKn : 0 ≤ |K| := abs_nonneg K
  set y := x ^ (1 / 8 : ℝ) with hydef
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hlog : Real.log x ≤ 8 * y := by
    have := Real.log_le_rpow_div hx0.le (by norm_num : (0:ℝ) < 1 / 8)
    rw [← hydef] at this; linarith
  have hxy : x ^ (-(1 / 4 : ℝ)) = 1 / (y * y) := by
    rw [Real.rpow_neg hx0.le, hydef, ← Real.rpow_add hx0, one_div]; norm_num
  have hxp : 0 ≤ x ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hx0.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hxp, hxy] at hb
  have hl2 : 1 / (16 * (1 + Real.log x)) ≤ K * (1 / (y * y)) :=
    hl.trans ((le_abs_self _).trans hb)
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have h3 : 1 / (144 * y) ≤ 1 / (16 * (1 + Real.log x)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h4 := h3.trans hl2
  have h5 : y ≤ 144 * K := by
    calc y = 144 * y * y * (1 / (144 * y)) := by field_simp
      _ ≤ 144 * y * y * (K * (1 / (y * y))) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 144 * K := by field_simp
  linarith [le_abs_self K]
