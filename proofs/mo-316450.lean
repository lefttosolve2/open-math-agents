import OMAStatements.S_mo_316450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316450.main := by
  constructor
  · decide
  · intro c h
    have he : 0 < Real.exp c := Real.exp_pos c
    rw [Real.exp_neg] at h
    have hmul : Real.exp c ≤ 2 := by
      have := (le_div_iff₀ he).mp h
      nlinarith
    exact (Real.le_log_iff_exp_le (by norm_num)).2 hmul