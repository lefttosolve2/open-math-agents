import OMAReductions.R_mo_62548_R2

/-!
Credit: @bigdegenenergy

H1 of reduction R2 for mo-62548: torsion-free groups with unique products have no
zero divisors in `K[G]` (Mathlib: `NoZeroDivisors R[A]` from `UniqueProds A`).
-/

theorem OMA.solution : OMA.R_mo_62548_R2.H1 := by
  intro G K _ _ _ _ hU a b hab
  haveI : UniqueProds G := hU
  exact mul_eq_zero.mp hab
