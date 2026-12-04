import OMAStatements.S_mo_352521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352521.main := by
  rintro V _ _ G _ hc ⟨v, hv⟩ hG
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact hw rfl
  | cons h _ =>
    have : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr ⟨_, h⟩
    omega
