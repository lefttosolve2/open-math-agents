import OMAStatements.S_mo_445167
import Mathlib

open OMA.S_mo_445167

theorem OMA.solution : type_of% @OMA.S_mo_445167.main := by
  intro I
  simp only [Matrix.det_fin_one_of]
  constructor
  · rintro ⟨v, hv, h | h⟩ <;> subst h
    · exact Ideal.eq_top_of_isUnit_mem _ hv isUnit_one
    · exact Ideal.eq_top_of_isUnit_mem _ hv isUnit_one.neg
  · rintro rfl
    exact ⟨1, Submodule.mem_top, Or.inl rfl⟩
