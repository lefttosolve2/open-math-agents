import OMAStatements.S_mo_455721
import Mathlib

open OMA.S_mo_455721 in
theorem OMA.solution : type_of% @OMA.S_mo_455721.main := by
  have h1 : inverse (1, 0) = (-1, 0) := by simp [inverse]
  have h2 : inverse (0, 1) = (0, -1) := by simp [inverse]
  have hb : ballOne = {(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1)} := by
    unfold ballOne generators
    rw [Finset.image_insert, Finset.image_singleton, h1, h2]
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    tauto
  have hc : ballOne.card = 5 := by
    rw [hb]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals norm_num [Prod.ext_iff]
  refine ⟨?_, hc, ?_⟩
  · intro s hs
    simp only [generators, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp [mul, inverse]
  · rw [hc]; norm_num
