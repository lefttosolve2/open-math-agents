import OMAStatements.S_mo_422166
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422166.main := by
  refine ⟨?_, ?_⟩
  · intro C _ D inst obj map hinj hid hcomp
    exact ⟨{ inst with
      id_comp := fun f => hinj _ _ (by rw [hcomp, hid, CategoryTheory.Category.id_comp])
      comp_id := fun f => hinj _ _ (by rw [hcomp, hid, CategoryTheory.Category.comp_id])
      assoc := fun f g h => hinj _ _ (by
        rw [hcomp, hcomp, hcomp, hcomp, CategoryTheory.Category.assoc]) }⟩
  · intro C _ _ D _ _ F _ data
    exact ⟨CategoryTheory.Monoidal.induced F data⟩
