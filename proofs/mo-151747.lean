import OMAStatements.S_mo_151747
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_151747.main := by
  intro b x c hc0 hc1 hc2 hc3
  have hc : c = b - 3/2 := rfl
  clear_value c
  have hb : b = c + 3/2 := by
    rw [hc]
    ring
  subst hb
  simp only [OMA.S_mo_151747.trunc, OMA.S_mo_151747.rising, Finset.sum_range_succ,
    Finset.prod_range_succ, Finset.sum_range_zero, Finset.prod_range_zero, Nat.factorial]
  push_cast
  field_simp
  ring
