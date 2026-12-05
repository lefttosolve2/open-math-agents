import OMAStatements.S_mo_286160
import Mathlib

open OMA.S_mo_286160

theorem OMA.solution : type_of% @OMA.S_mo_286160.main := by
  intro h hh
  obtain ⟨hl, hu⟩ := abs_lt.mp hh
  constructor <;> simp [clip, clipSlope, max_def, min_def] <;>
    (repeat' split) <;> linarith
