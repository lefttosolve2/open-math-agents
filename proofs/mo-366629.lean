import OMAStatements.S_mo_366629
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_366629.main := by
  intro x hx t
  let F := fun s : ℝ => ∫ u in (0 : ℝ)..s, x u
  have hF (s : ℝ) : HasDerivAt F (x s) s :=
    intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable _ _)
      hx.stronglyMeasurable.stronglyMeasurableAtFilter hx.continuousAt
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt
  have hd (s : ℝ) : HasDerivAt (fun z => (t-z)*F z) ((t-s)*x s - F s) s := by
    have h := ((hasDerivAt_const s t).sub (hasDerivAt_id s)).mul (hF s)
    change HasDerivAt (fun z => (t-z)*F z) ((0-1)*F s + (t-s)*x s) s at h
    rw [show (t-s)*x s - F s = (0-1)*F s + (t-s)*x s by ring]
    exact h
  have hC : Continuous (fun y : ℝ => (t-y)*x y) := (continuous_const.sub continuous_id).mul hx
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := t) (fun s _ => hd s) ((hC.sub hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hC.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at hi
  have hzero : F 0 = 0 := by simp [F]
  have hz : (∫ s in (0:ℝ)..t, (t-s)*x s) - ∫ s in (0:ℝ)..t, F s = 0 := by
    simpa [hzero] using hi
  apply sub_eq_zero.mp
  simpa [F] using hz
