import OMAStatements.S_mo_346973
import Mathlib

/-! `a³ + b³ - c³` is a nonzero integer by Fermat's theorem for exponent 3
(Mathlib's `fermatLastTheoremThree`), so its absolute value is at least `1`. -/

theorem OMA.solution : type_of% @OMA.S_mo_346973.main := by
  intro a b c ha hb hc
  have h := fermatLastTheoremThree a b c (by omega) (by omega) (by omega)
  have hne : (a : ℤ) ^ 3 + (b : ℤ) ^ 3 - (c : ℤ) ^ 3 ≠ 0 := by
    intro h0
    apply h
    have : ((a ^ 3 + b ^ 3 : ℕ) : ℤ) = ((c ^ 3 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  exact Int.one_le_abs hne
