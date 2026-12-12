import OMAStatements.S_mo_50051
import Mathlib
open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_50051.main := by
  intro A B C D a b c d e f g θ h
  rw [integral2_divergence_prod_of_hasFDerivAt A B C D 0 0 1 1
    a.continuousOn b.continuousOn (fun p _ => c p) (fun p _ => d p) e,
    intervalIntegral.integral_congr (μ := volume) g,
    intervalIntegral.integral_congr (μ := volume) f]
  simpa using congrArg (fun x : ℝ => (x : Real.Angle))
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => h t ht)
      ((a.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)).symm
