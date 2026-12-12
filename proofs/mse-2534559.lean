import OMAStatements.S_mse_2534559
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2534559.main := by
  intro a b hab h
  have h1 := Cardinal.mk_Ioo_real hab
  have hc : Countable (Set.Ioo a b) := h.to_subtype
  have h2 : Cardinal.mk (Set.Ioo a b) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [h1] at h2
  exact absurd Cardinal.aleph0_lt_continuum (not_lt.mpr h2)
