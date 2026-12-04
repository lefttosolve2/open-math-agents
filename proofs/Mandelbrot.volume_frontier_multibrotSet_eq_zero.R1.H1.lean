import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1

-- Step Mandelbrot.volume_frontier_multibrotSet_eq_zero.R1.H1: hypothesis H1 of reduction Mandelbrot.volume_frontier_multibrotSet_eq_zero.R1
-- For n = 0 the multibrot set is all of the plane, for n = 1 it is the single point 0.

open Topology Set Function Filter Bornology Metric MeasureTheory Mandelbrot

namespace OMAHelp_multibrotVol

lemma iter0 (c : ℂ) (k : ℕ) : (fun z : ℂ ↦ z ^ 0 + c)^[k + 1] 0 = 1 + c := by
  rw [Function.iterate_succ_apply']
  simp

lemma iter1 (c : ℂ) (k : ℕ) : (fun z : ℂ ↦ z ^ 1 + c)^[k] 0 = (k : ℂ) * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    push_cast; ring

lemma set0 : multibrotSet 0 = univ := by
  ext c
  simp only [multibrotSet, mem_setOf_eq, mem_univ, iff_true]
  intro h
  have h2 := (tendsto_norm_cobounded_atTop.comp h).eventually_gt_atTop (‖1 + c‖)
  rw [eventually_atTop] at h2
  obtain ⟨N, hN⟩ := h2
  have := hN (N + 1) (by omega)
  simp only [Function.comp_apply] at this
  rw [iter0] at this
  exact lt_irrefl _ this

lemma set1 : multibrotSet 1 = {0} := by
  ext c
  simp only [multibrotSet, mem_setOf_eq, mem_singleton_iff]
  constructor
  · intro h
    by_contra hc
    apply h
    simp_rw [iter1]
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp_rw [norm_mul, Complex.norm_natCast]
    exact Tendsto.atTop_mul_const (norm_pos_iff.mpr hc) tendsto_natCast_atTop_atTop
  · rintro rfl h
    simp_rw [iter1, mul_zero] at h
    have h2 := (tendsto_norm_cobounded_atTop.comp h).eventually_gt_atTop (0 : ℝ)
    obtain ⟨N, hN⟩ := h2.exists
    simp at hN

end OMAHelp_multibrotVol

open OMAHelp_multibrotVol in
theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1.H1 := by
  intro n hn
  interval_cases n
  · rw [set0, frontier_univ, measure_empty]
  · rw [set1]
    exact measure_mono_null (fun x hx => by simpa [closure_singleton] using frontier_subset_closure hx) (measure_singleton 0)
