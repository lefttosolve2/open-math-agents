import OMAStatements.S_mo_151747
import Mathlib

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_151747.main := by
  intro b x c h0 h1 h2 h3
  have hc : c = b - 3 / 2 := rfl
  have hb : b = c + 3 / 2 := by rw [hc]; ring
  clear_value c
  subst hb
  simp only [OMA.S_mo_151747.trunc, OMA.S_mo_151747.rising, Finset.sum_range_succ,
    Finset.prod_range_succ, Finset.sum_range_zero, Finset.prod_range_zero, Nat.factorial]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
  push_cast
  field_simp
  ring
