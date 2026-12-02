import OMAStatements.S_mo_388636
import Mathlib

/-!
Proof of mo-388636: Mathlib's proof of Fermat's Last Theorem for exponent 3
(`fermatLastTheoremThree`).
Credit: @yhay81
-/

theorem OMA.solution : type_of% @OMA.S_mo_388636.main := by
  intro a b c ha hb hc
  exact fermatLastTheoremThree a b c ha.ne' hb.ne' hc.ne'
