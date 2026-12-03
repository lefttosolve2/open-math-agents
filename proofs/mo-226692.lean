import OMAStatements.S_mo_226692
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_226692.main := by
  intro G _ H K _ h
  have hdvd : K.index ∣ H.index := Subgroup.index_dvd_of_le h
  exact ⟨hdvd, Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hdvd⟩
