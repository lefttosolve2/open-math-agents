import OMAStatements.S_mo_92112
import Mathlib.Tactic

/-!
# Proof for MO 92112 (Two Vandermonde columns in a finite plane)

For `p` prime, `ZMod p` is an integral domain (`Fact p.Prime`). From `s = t` and `s * x = t * y`,
we obtain `s * (x - y) = 0`, and since `x ≠ y`, we get `s = 0` and hence `t = 0`.
-/

/-- Proves `OMA.S_mo_92112.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_92112.main := by
  intro p hp x y s t hxy hst hmul
  haveI : Fact p.Prime := ⟨hp⟩
  subst hst
  have hsub : s * (x - y) = 0 := by linear_combination hmul
  have hs : s = 0 := (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hxy)
  exact ⟨hs, hs⟩
