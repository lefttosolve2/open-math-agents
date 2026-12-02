import OMAStatements.S_mo_346973
import Mathlib

open OMA.S_mo_346973 

theorem OMA.solution : type_of% @OMA.S_mo_346973.main := by
  intro a b c ha hb hc
  have h := fermatLastTheoremThree a b c ha.ne' hb.ne' hc.ne'
  have : ((a : ℤ) ^ 3 + (b : ℤ) ^ 3 - (c : ℤ) ^ 3) ≠ 0 := by
    intro h0
    apply h
    have : ((a ^ 3 + b ^ 3 : ℕ) : ℤ) = ((c ^ 3 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  exact Int.one_le_abs this
