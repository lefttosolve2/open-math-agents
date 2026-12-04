import OMAStatements.S_mo_266152
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_266152.main := by
  intro a b ha hb
  have hb_lt : b < Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Real.lt_sqrt hb.le]; nlinarith
  have ha_lt : a < Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Real.lt_sqrt ha.le]; nlinarith
  constructor <;> linarith
