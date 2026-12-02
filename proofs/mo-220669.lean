import OMAStatements.S_mo_220669
import Mathlib

open OMA.S_mo_220669 

theorem OMA.solution : type_of% @OMA.S_mo_220669.main := by
  intro m n a b h
  obtain ⟨x, hx⟩ := Nat.chineseRemainder h a b
  exact ⟨x, hx.1, hx.2⟩
