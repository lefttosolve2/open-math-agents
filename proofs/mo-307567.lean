import OMAStatements.S_mo_307567
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c hε hε3 hc h1 h2 h3
  rcases le_total 0 (a + b) with hs | hs
  · nlinarith [mul_nonneg hε.le hs, mul_nonneg (sub_nonneg.mpr hε3) hs]
  · nlinarith [mul_nonneg hε.le (neg_nonneg.mpr hs)]
