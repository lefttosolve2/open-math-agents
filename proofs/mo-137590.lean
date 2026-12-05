import OMAStatements.S_mo_137590
import Mathlib
open OMA.S_mo_137590 MeasureTheory
open scoped Interval Matrix Matrix.Norms.Elementwise
 theorem OMA.solution : type_of% @OMA.S_mo_137590.main := by
  intro p q u hu hg
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hi : Continuous (fun s => (u s)⁻¹) := by
    have he : (fun s => (u s)⁻¹) = fun s => (u s).adjugate := by
      funext s
      simp [Matrix.inv_def, (hg s).2]
    rw [he]
    exact hu.continuous.matrix_adjugate
  have hc : Continuous (coeff u) := by
    unfold coeff
    fun_prop
  refine ⟨?_, ?_, ?_⟩
  · unfold H
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ continuous_fst
    exact hc.comp (continuous_snd.prodMk (continuous_fst.snd))
  · intro t z
    have hz : Continuous (fun r : ℝ => coeff u (r,z)) := hc.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_hasDerivAt_right (hz.intervalIntegrable ..) (hz.stronglyMeasurableAtFilter _ _) hz.continuousAt
  · simp [F,H]
