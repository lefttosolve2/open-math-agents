import OMAStatements.S_mo_421001
import Mathlib

open MeasureTheory Filter Set Topology intervalIntegral OMA.S_mo_421001

theorem OMA.solution : type_of% @OMA.S_mo_421001.main := by
  intro C T a hC ha
  have hA (t : ℝ) : HasDerivAt (A a) (a t) t :=
    integral_hasDerivAt_right (ha.intervalIntegrable _ _) (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  let g (t : ℝ) := Real.exp (C * A a t)
  have hgd (t : ℝ) : HasDerivAt g (g t * (C * a t)) t :=
    ((hA t).const_mul C).exp
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hgd t).continuousAt
  have hFd (t : ℝ) : HasDerivAt (F C T a) (-g t) t :=
    integral_hasDerivAt_left (hgc.intervalIntegrable _ _) (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  have hpos (t : ℝ) (ht : t < T) : 0 < F C T a t := by
    apply intervalIntegral.integral_pos ht hgc.continuousOn
    · exact fun _ _ => (Real.exp_pos _).le
    · exact ⟨t, left_mem_Icc.mpr ht.le, Real.exp_pos _⟩
  constructor
  · intro t ht
    have hn : C * F C T a t ≠ 0 := (mul_pos hC (hpos t ht)).ne'
    have hd : HasDerivAt (X C T a)
        ((g t * (C * a t) * (C * F C T a t) - g t * (C * (-g t))) / (C * F C T a t)^2) t :=
      (hgd t).div ((hFd t).const_mul C) hn
    convert hd using 1
    unfold X
    change C * (g t / (C * F C T a t)) * (a t + g t / (C * F C T a t)) = _
    field_simp [hC.ne', (hpos t ht).ne']
    ring
  · have hf : Tendsto (fun t => C * F C T a t) (𝓝[<] T) (𝓝 (0 : ℝ)) := by
      have hh := ((hFd T).const_mul C).continuousAt.continuousWithinAt (s := Iio T)
      simpa only [ContinuousWithinAt, F, integral_same, mul_zero] using hh
    have hfPos : Tendsto (fun t => C * F C T a t) (𝓝[<] T) (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hC (hpos t ht)
    have hg : Tendsto g (𝓝[<] T) (𝓝 (g T)) := hgc.continuousAt.continuousWithinAt
    change Tendsto (fun t => g t / (C * F C T a t)) (𝓝[<] T) atTop
    simpa only [div_eq_mul_inv, Pi.inv_apply] using
      hg.pos_mul_atTop (Real.exp_pos (C * A a T)) hfPos.inv_tendsto_nhdsGT_zero
