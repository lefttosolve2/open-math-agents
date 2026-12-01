import OMAStatements.S_mo_429496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429496.main := by
  intro x
  constructor
  · intro h
    have h₀ := h 0
    norm_num at h₀
    constructor
    · linarith [neg_le_abs x, neg_le_abs (x - 1)]
    · linarith [le_abs_self x, le_abs_self (x - 1)]
  · rintro ⟨hx, hx'⟩ z
    rw [abs_of_nonneg hx, abs_of_nonpos (sub_nonpos.mpr hx')]
    linarith [le_abs_self z, neg_le_abs (z - 1)]
