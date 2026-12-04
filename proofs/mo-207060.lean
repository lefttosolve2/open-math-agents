import OMAStatements.S_mo_207060
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207060.main := by
  intro v ω p q _ h1 h2
  have h3 : crossProduct ω p = crossProduct ω q := add_left_cancel (h1.trans h2.symm)
  have h4 : crossProduct ω (p - q) = 0 := by
    rw [map_sub, h3, sub_self]
  exact ⟨h4, fun hli => (crossProduct_ne_zero_iff_linearIndependent.mpr hli) h4⟩
