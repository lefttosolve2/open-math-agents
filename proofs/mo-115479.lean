import OMAStatements.S_mo_115479
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_115479.main := by
  intro a b c d k l ha hb hc hd hne hkl h1 h2
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> omega
