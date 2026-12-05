import OMAStatements.S_mo_296574
import Mathlib

/-!
On the finite measure space `Icc a b`, Hölder gives for each horizontal slice
`‖g‖_q ≤ ‖g‖_p * μ(univ) ^ (1/q - 1/p)` (the slices are continuous, hence measurable).
Taking suprema, the `q`-seminorm is bounded by a finite constant times the `p`-seminorm,
so convergence to `0` transfers by squeezing.
-/

open MeasureTheory Set Filter in
theorem OMA.solution : type_of% @OMA.S_mo_296574.main := by
  intro p q F f hq hqp hF hf hconv a b
  have hexp : 0 ≤ 1 / q.toReal - 1 / p.toReal := by
    rcases eq_or_ne p ⊤ with hp | hp
    · rw [hp, ENNReal.toReal_top, div_zero, sub_zero]
      exact one_div_nonneg.mpr ENNReal.toReal_nonneg
    · have hq1 : 1 ≤ q.toReal := by
        have := ENNReal.toReal_mono (ne_top_of_le_ne_top hp hqp) hq
        rwa [ENNReal.toReal_one] at this
      have hqp' : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp hqp
      have := one_div_le_one_div_of_le (by linarith) hqp'
      linarith
  have hμ : (volume.restrict (Icc a b) : Measure ℝ) univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hC : (volume.restrict (Icc a b) : Measure ℝ) univ ^ (1 / q.toReal - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hexp hμ
  have hcont : ∀ n (y : {y : ℝ // 0 < y}),
      Continuous (fun x : ℝ => (F n - f) ((x : ℂ) + (y.val : ℂ) * Complex.I)) := by
    intro n y
    have h1 : ContinuousOn (F n - f) {z : ℂ | 0 < z.im} := ((hF n).sub hf).continuousOn
    have h2 : Continuous (fun x : ℝ => (x : ℂ) + (y.val : ℂ) * Complex.I) := by fun_prop
    exact h1.comp_continuous h2 (fun x => by simp [y.property])
  have hstep : ∀ n, OMA.S_mo_296574.hseminorm q (F n - f) a b ≤
      OMA.S_mo_296574.hseminorm p (F n - f) a b *
        (volume.restrict (Icc a b) : Measure ℝ) univ ^ (1 / q.toReal - 1 / p.toReal) := by
    intro n
    unfold OMA.S_mo_296574.hseminorm
    refine iSup_le fun y => ?_
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp (hcont n y).aestronglyMeasurable).trans ?_
    gcongr
    exact le_iSup_of_le y le_rfl
  have hlim := ENNReal.Tendsto.mul_const (hconv a b) (Or.inr hC)
  rw [zero_mul] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hstep
