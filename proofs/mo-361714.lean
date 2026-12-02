import OMAStatements.S_mo_361714
import Mathlib

/-! Fermat's last theorem for exponents divisible by 3 or 4, from Mathlib's
`fermatLastTheoremThree`, `fermatLastTheoremFour` and `FermatLastTheoremFor.mono`. -/

theorem OMA.solution : type_of% @OMA.S_mo_361714.main := by
  intro n hn a b c ha hb hc
  have h : FermatLastTheoremFor n := by
    rcases hn with h3 | h4
    · exact fermatLastTheoremThree.mono h3
    · exact fermatLastTheoremFour.mono h4
  exact h a b c ha.ne' hb.ne' hc.ne'
