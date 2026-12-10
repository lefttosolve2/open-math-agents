import OMAStatements.S_mo_223803
import Mathlib

open OMA.S_mo_223803 Polynomial

theorem OMA.mo223803.t5 : MirRel 5 := by
  simp only [MirRel, mir]
  rw [show Finset.Icc 1 (5 - 1) = {1, 2, 3, 4} by rfl]
  norm_num [Finset.sum_insert]
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

theorem OMA.mo223803.t7 : MirRel 7 := by
  simp only [MirRel, mir]
  rw [show Finset.Icc 1 (7 - 1) = {1, 2, 3, 4, 5, 6} by rfl]
  norm_num [Finset.sum_insert]
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

theorem OMA.mo223803.t11 : MirRel 11 := by
  simp only [MirRel, mir]
  rw [show Finset.Icc 1 (11 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by rfl]
  norm_num [Finset.sum_insert]
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

theorem OMA.mo223803.t13 : MirRel 13 := by
  simp only [MirRel, mir]
  rw [show Finset.Icc 1 (13 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} by rfl]
  norm_num [Finset.sum_insert]
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

theorem OMA.solution : type_of% @OMA.S_mo_223803.main := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact OMA.mo223803.t5
  · exact OMA.mo223803.t7
  · exact OMA.mo223803.t11
  · exact OMA.mo223803.t13
