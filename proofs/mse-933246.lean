import OMAStatements.S_mse_933246
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_933246.main := by
  intro f hf h0
  rw [continuous_iff_continuousAt]
  intro x
  have e : (fun y => f x * f (y - x)) = f := by
    funext y
    rw [← hf]
    congr 1
    ring
  have h1 : ContinuousAt (fun y => f (y - x)) x :=
    ContinuousAt.comp_of_eq (g := f) (f := fun y => y - x) h0
      (continuousAt_id.sub continuousAt_const) (sub_self x)
  have h2 : ContinuousAt (fun y => f x * f (y - x)) x := continuousAt_const.mul h1
  rwa [e] at h2
