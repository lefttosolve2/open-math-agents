import OMAStatements.S_mo_474411
import Mathlib

open Filter MeasureTheory Set OMA.S_mo_474411

open scoped ENNReal

private theorem integrable_solution {x : ℝ → ℝ} (hc : ContinuousOn x (Ioc 0 1))
    (hb : ∃ M : ℝ, ∀ t ∈ Ioc 0 1, |x t| ≤ M) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    IntervalIntegrable x volume 0 t := by
  obtain ⟨M, hM⟩ := hb
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
  have hfinite : (volume : Measure ℝ) (Ioc 0 t) ≠ ∞ := by simp
  refine (integrableOn_const (C := M) hfinite).mono'
    ((hc.mono (Ioc_subset_Ioc_right ht.2)).aestronglyMeasurable measurableSet_Ioc) ?_
  exact (ae_restrict_iff' measurableSet_Ioc).mpr
    (ae_of_all _ fun s hs => by simpa [Real.norm_eq_abs] using hM s (Ioc_subset_Ioc_right ht.2 hs))

theorem OMA.solution : type_of% @OMA.S_mo_474411.main := by
  intro g x hg
  let G (t : ℝ) : ℝ := ∫ s in 0..t, g s
  have hG (t : ℝ) : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter volume (nhds t)) hg.continuousAt
  have hcG : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
  let p (t : ℝ) : ℝ := t * g t + G t
  have hpc : Continuous p := (continuous_id.mul hg).add hcG
  have hp (b : ℝ) : Continuous (fun t => p t + b) :=
    hpc.add continuous_const
  have hpart (b : ℝ) (t : ℝ) (ht : 0 < t) :
      (p t + b) - (∫ s in 0..t, p s + b) / t = t * g t := by
    have hh : (∫ s in 0..t, p s + b) = t * (G t + b) := by
      have hd (u : ℝ) : HasDerivAt (fun t => t * (G t + b)) (p u + b) u := by
        have hh : HasDerivAt (fun t : ℝ => t * (G t + b))
            (1 * (G u + b) + u * g u) u :=
          (hasDerivAt_id u).fun_mul ((hG u).add_const b)
        have he : 1 * (G u + b) + u * g u = p u + b := by
          unfold p
          ring
        exact he ▸ hh
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        ((hp b).intervalIntegrable _ _)]
      ring
    rw [hh, mul_div_cancel_left₀ _ ht.ne']
    unfold p
    ring
  constructor
  · rintro ⟨hx, hb, he⟩
    let z (t : ℝ) := x t - p t
    let H (t : ℝ) := ∫ s in 0..t, z s
    let q (t : ℝ) := H t / t
    have hi (t : ℝ) (ht : t ∈ Ioc 0 1) : IntervalIntegrable z volume 0 t := by
      exact (integrable_solution hx hb ht).sub (hpc.intervalIntegrable 0 t)
    have hq (t : ℝ) (ht : t ∈ Ioc 0 1) : z t = q t := by
      dsimp only [z, q, H]
      rw [intervalIntegral.integral_sub (integrable_solution hx hb ht)
        (hpc.intervalIntegrable 0 t), sub_div]
      have e := he t ht
      have e' := hpart 0 t ht.1
      simp only [add_zero] at e'
      linarith
    have hdz (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivAt q 0 t := by
      have hloc : ContinuousAt z t :=
        ((hx.sub ((continuous_id.mul hg).add hcG).continuousOn) t
          (Ioo_subset_Ioc_self ht)).continuousAt
          (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ioc_self)
      have hd : HasDerivAt H (z t) t := intervalIntegral.integral_hasDerivAt_right
        (hi t (Ioo_subset_Ioc_self ht)) ⟨Ioo 0 1, Ioo_mem_nhds ht.1 ht.2,
          ((hx.sub hpc.continuousOn).mono Ioo_subset_Ioc_self).aestronglyMeasurable measurableSet_Ioo⟩ hloc
      have hd' : HasDerivAt q ((z t * t - H t) / t ^ 2) t := by
        have he := hd.fun_div (hasDerivAt_id t) ht.1.ne'
        rw [mul_one] at he
        exact he
      have hzero : (z t * t - H t) / t ^ 2 = 0 := by
        rw [hq t (Ioo_subset_Ioc_self ht)]
        unfold q
        field_simp [ht.1.ne']
        ring
      exact hzero ▸ hd'
    refine ⟨q 1, fun t ht => ?_⟩
    have hcont : ContinuousOn q (Icc t 1) := by
      apply ContinuousOn.div
      · have hh : IntegrableOn z (uIcc 0 1) := by
          rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
            (hi 1 (by norm_num))
        refine (intervalIntegral.continuousOn_primitive_interval hh).mono ?_
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        exact Icc_subset_Icc_left ht.1.le
      · exact continuous_id.continuousOn
      · intro u hu
        exact (ht.1.trans_le hu.1).ne'
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := q) (f' := fun _ => 0)
      ht.2 hcont (fun u hu => hdz u ⟨ht.1.trans hu.1, hu.2⟩) (by simp)
    have e' : q 1 = q t := sub_eq_zero.mp (by simpa using e.symm)
    have he' := hq t ht
    dsimp [z, p] at he' ⊢
    linarith
  · rintro ⟨b, hb⟩
    have heq : EqOn x (fun t => p t + b) (Ioc 0 1) := hb
    refine ⟨(hp b).continuousOn.congr heq, ?_, ?_⟩
    · obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (f := fun t => |p t + b|)
        (hp b).abs.continuousOn
      exact ⟨M, fun t ht => by rw [hb t ht]; exact hM ⟨t, Ioc_subset_Icc_self ht, rfl⟩⟩
    · intro t ht
      rw [hb t ht]
      rw [intervalIntegral.integral_congr_Ioo_of_le ht.1.le
        (fun s hs => hb s (Ioc_subset_Ioc_right ht.2 (Ioo_subset_Ioc_self hs)))]
      exact hpart b t ht.1
