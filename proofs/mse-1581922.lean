import OMAStatements.S_mse_1581922
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1581922.main := by
  intro f hm hc h1 x0 hx0
  have hcomp : ContinuousAt (fun x => f (x / x0)) x0 := by
    apply ContinuousAt.comp (g := f) (f := fun x => x / x0)
    · show ContinuousAt f (x0 / x0)
      rw [div_self hx0]
      exact hc
    · exact continuousAt_id.div_const x0
  have he : f = fun x => f x0 * f (x / x0) := by
    funext x
    rw [← hm]
    congr 1
    field_simp
  rw [he]
  exact continuousAt_const.mul hcomp
