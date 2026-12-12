import OMAStatements.S_mo_223803
import Mathlib

open OMA.S_mo_223803 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_223803.main := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
  · simp [MirRel, mir, Finset.sum_Icc_succ_top]
    ring_nf
    reduce_mod_char
    ring_nf
    reduce_mod_char
