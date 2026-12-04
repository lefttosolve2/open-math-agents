import OMAStatements.S_mo_434832

-- Credit: @Oceanswave

/-!
For `n = 0`, `Nat.totient 0 = 0`, which is divisible by every natural number. For `n = m + 1`,
the unit group `(ZMod (m + 1))ˣ` is finite of cardinality `Nat.totient (m + 1)`, so by Lagrange's
theorem (`orderOf_dvd_card`) the order of any unit divides `Nat.totient (m + 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_434832.main := by
  intro n a
  cases n with
  | zero =>
    rw [Nat.totient_zero]
    exact dvd_zero _
  | succ m =>
    rw [← ZMod.card_units_eq_totient (m + 1)]
    exact orderOf_dvd_card
