import OMAStatements.S_mo_145852
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145852.main := by
  intro n x hx
  constructor
  · intro i
    rw [sub_add_cancel, one_div, inv_inv]
  · constructor
    · intro h i
      have h1 := h i
      rw [sub_nonneg, le_div_iff₀ (hx i)] at h1
      linarith
    · intro h i
      rw [sub_nonneg, le_div_iff₀ (hx i)]
      linarith [h i]
