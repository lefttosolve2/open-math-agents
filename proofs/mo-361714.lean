import OMAStatements.S_mo_361714
import Mathlib

open OMA.S_mo_361714 

theorem OMA.solution : type_of% @OMA.S_mo_361714.main := by
  intro n hn a b c ha hb hc
  rcases hn with h | h
  · exact (fermatLastTheoremThree.mono h) a b c ha.ne' hb.ne' hc.ne'
  · exact (fermatLastTheoremFour.mono h) a b c ha.ne' hb.ne' hc.ne'
