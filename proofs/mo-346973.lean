import OMAStatements.S_mo_346973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_346973.main := by
  intro a b c ha hb hc
  have h := fermatLastTheoremThree a b c ha.ne' hb.ne' hc.ne'
  have hne : (a:ℤ)^3 + (b:ℤ)^3 - (c:ℤ)^3 ≠ 0 := by
    intro e
    apply h
    have h2 : ((a^3+b^3 : ℕ):ℤ) = ((c^3:ℕ):ℤ) := by
      push_cast
      linarith
    exact_mod_cast h2
  exact Int.one_le_abs hne
