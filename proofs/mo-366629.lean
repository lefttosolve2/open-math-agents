import OMAStatements.S_mo_366629
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366629.main := by
  intro x hx t
  have hv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => ∫ v in (0 : ℝ)..u, x v) (x s) s :=
    fun s _ => (hx.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hu : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s : ℝ => t - s) ((fun _ : ℝ => (-1 : ℝ)) s) s :=
    fun s _ => by simpa using (hasDerivAt_id s).const_sub t
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    intervalIntegrable_const (hx.intervalIntegrable _ _)
  rw [h]
  simp
