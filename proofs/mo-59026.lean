import OMAStatements.S_mo_59026
import Mathlib

/-! Mathlib's Cauchy integral theorem for a disc, with an empty exceptional set. -/

theorem OMA.solution : type_of% @OMA.S_mo_59026.main := by
  intro f c R h0 hc hd
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable h0 Set.countable_empty hc
    (fun z hz => hd z hz.1)
