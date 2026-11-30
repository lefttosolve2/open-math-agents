import OMAStatements.S_mo_220938
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_220938.main := by
  intro n
  have hnat : (n + 1) * catalan n = Nat.choose (2 * n) n := by
    rw [catalan_eq_centralBinom_div,
      Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n),
      Nat.centralBinom_eq_two_mul_choose]
  exact_mod_cast hnat
