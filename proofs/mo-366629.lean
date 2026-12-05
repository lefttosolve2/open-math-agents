import OMAStatements.S_mo_366629
open OMA.S_mo_366629
open MeasureTheory
namespace OMAAux_S_mo_366629

theorem main_aux : ∀ (x : ℝ → ℝ) (hx : Continuous x) (t : ℝ),
    (∫ s in (0 : ℝ)..t, (t-s)*x s) =
      ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, x u  := by
  intro x hx t
  have hP : ∀ s : ℝ, HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, x u) (x s) s := fun s =>
    (hx.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hPc : Continuous (fun s : ℝ => ∫ u in (0 : ℝ)..s, x u) :=
    continuous_iff_continuousAt.2 fun s => (hP s).continuousAt
  have hu : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun s => t - s) (-1) s := fun s _ => by
    simpa using (hasDerivAt_id s).const_sub t
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := t)
    (u := fun s => t - s) (v := fun s => ∫ u in (0 : ℝ)..s, x u) (u' := fun _ => (-1 : ℝ)) (v' := x)
    hu (fun s _ => hP s) intervalIntegrable_const (hx.intervalIntegrable _ _)
  rw [h]
  simp [intervalIntegral.integral_neg]
end OMAAux_S_mo_366629

theorem OMA.solution : type_of% @OMA.S_mo_366629.main := by exact @OMAAux_S_mo_366629.main_aux
