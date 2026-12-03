import OMAStatements.S_mo_226692
import Mathlib

open OMA.S_mo_226692


theorem OMA.solution : type_of% @OMA.S_mo_226692.main := by
  intro G _ H K _ h
  have hd : K.index ∣ H.index := Subgroup.index_dvd_of_le h
  exact ⟨hd, Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hd⟩
