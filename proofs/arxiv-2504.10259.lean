import OMAStatements.S_arxiv_2504_10259
import Mathlib

/-!
Change of variable `y ↦ y - s` in the integral defining the blur: Lebesgue measure on the plane
is translation invariant, and `f (x - (y - s)) = f (x - y + s)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_10259.main := by
  intro p f s
  funext x
  show ∫ y, f (x - y) * p y = ∫ y, f (x - y + s) * p (y - s)
  rw [← MeasureTheory.integral_sub_right_eq_self (fun z : ℝ × ℝ => f (x - z) * p z) s]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show f (x - (y - s)) * p (y - s) = f (x - y + s) * p (y - s)
  rw [show x - (y - s) = x - y + s by abel]
