import OMAStatements.S_mo_374179
import Mathlib.Tactic

open MeasureTheory Real Set
open OMA.S_mo_374179

private noncomputable def compressed (t : ℝ) : ℝ := 1 - density t

private noncomputable def stripMode (t x : ℝ) : ℝ := sinh (compressed t) * sin x

private theorem density_deriv (t : ℝ) : HasDerivAt density (-density t) t := by
  change HasDerivAt (fun s : ℝ => exp (-s)) (-exp (-t)) t
  simpa using (hasDerivAt_id t).neg.exp

private theorem compressed_deriv (t : ℝ) :
    HasDerivAt compressed (density t) t := by
  unfold compressed
  simpa using (density_deriv t).const_sub (1 : ℝ)

private theorem first_time (x : ℝ) :
    (fun t => deriv (fun r => stripMode r x) t) =
      fun t => (cosh (compressed t) * density t) * sin x := by
  funext t
  exact ((Real.hasDerivAt_sinh _).comp t (compressed_deriv t) |>.mul_const (sin x)).deriv

private theorem second_time (t x : ℝ) :
    deriv (fun s => (cosh (compressed s) * density s) * sin x) t =
      (sinh (compressed t) * density t * density t +
        cosh (compressed t) * (-density t)) * sin x := by
  exact (((Real.hasDerivAt_cosh _).comp t (compressed_deriv t)).mul
    (density_deriv t) |>.mul_const (sin x)).deriv

private theorem second_space (t x : ℝ) :
    deriv (fun z => deriv (stripMode t) z) x = -(sinh (compressed t) * sin x) := by
  have hfirst : (fun z => deriv (stripMode t) z) =
      fun z => sinh (compressed t) * cos z := by
    funext z
    exact ((Real.hasDerivAt_sin z).const_mul _).deriv
  rw [hfirst]
  simpa only [mul_neg] using ((Real.hasDerivAt_cos x).const_mul (sinh (compressed t))).deriv

private theorem weighted :
    IntegrableOn (fun p : ℝ × ℝ => stripMode p.1 p.2 ^ 2 * density p.1) strip := by
  let left : Set ℝ := Ioi 0
  let right : Set ℝ := Ioo 0 π
  let μ : Measure ℝ := volume.restrict left
  let ν : Measure ℝ := volume.restrict right
  have hμ : Integrable density μ := integrableOn_exp_neg_Ioi 0
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top⟩
  have hmajor := hμ.mul_prod (integrable_const (sinh 1 ^ 2) :
    Integrable (fun _ : ℝ => sinh 1 ^ 2) ν)
  have hprod : μ.prod ν = (volume : Measure (ℝ × ℝ)).restrict strip := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_restrict left right
  rw [hprod] at hmajor
  refine hmajor.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold stripMode compressed density
    fun_prop
  · have hstrip : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo
    filter_upwards [ae_restrict_mem hstrip] with p hp
    have ht : 0 < p.1 := hp.1
    have he : 0 < density p.1 := exp_pos _
    have hl : 0 ≤ compressed p.1 := by
      unfold compressed density
      linarith [exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)]
    have hu : compressed p.1 ≤ 1 := by
      unfold compressed
      linarith
    have hb : |sinh (compressed p.1) * sin p.2| ≤ sinh 1 := by
      rw [abs_mul, abs_sinh, abs_of_nonneg hl]
      calc
        sinh (compressed p.1) * |sin p.2| ≤ sinh (compressed p.1) * 1 :=
          mul_le_mul_of_nonneg_left (abs_sin_le_one _) (sinh_nonneg_iff.mpr hl)
        _ ≤ sinh 1 := by simpa using sinh_le_sinh.mpr hu
    change ‖stripMode p.1 p.2 ^ 2 * density p.1‖ ≤ density p.1 * sinh 1 ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) he.le), mul_comm (density p.1)]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
      simpa only [stripMode, abs_of_nonneg (sinh_nonneg_iff.mpr zero_le_one)] using hb)) he.le

theorem OMA.solution : type_of% @OMA.S_mo_374179.main := by
  refine ⟨?_, stripMode, ?_, ?_, ?_, ?_, ?_, weighted⟩
  · intro t ht
    have hpos : 0 < density t := exp_pos _
    have hle : density t ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    exact ⟨by positivity, by nlinarith⟩
  · unfold stripMode compressed density
    fun_prop
  · intro p _
    have hfirst : deriv (fun r => stripMode r p.2) p.1 =
        (cosh (compressed p.1) * density p.1) * sin p.2 :=
      congrFun (first_time p.2) p.1
    unfold laplace
    rw [hfirst, first_time, second_time, second_space]
    have hnonzero : density p.1 ≠ 0 := (exp_pos _).ne'
    field_simp
    ring
  · intro t
    simp [stripMode]
  · intro x
    simp [stripMode, compressed, density]
  · have hpos : 0 < compressed 1 := by
      unfold compressed density
      linarith [exp_lt_one_iff.mpr (by norm_num : -(1 : ℝ) < 0)]
    simpa [stripMode] using (sinh_pos_iff.mpr hpos).ne'
