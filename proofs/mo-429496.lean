import OMAStatements.S_mo_429496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429496.main := by
  intro x
  constructor
  · intro h
    have h0 := h 0
    norm_num at h0
    exact ⟨by linarith [neg_abs_le x, neg_abs_le (x - 1)],
      by linarith [le_abs_self x, le_abs_self (x - 1)]⟩
  · rintro ⟨h1, h2⟩ z
    rw [abs_of_nonneg h1, abs_of_nonpos (by linarith : x - 1 ≤ 0)]
    linarith [le_abs_self z, neg_abs_le (z - 1)]
