import OMAStatements.S_mo_151747
import Mathlib

-- Proof against a statement another account has sent (pull request 150085); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151747.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_151747.main := by
  intro b x c hc0 hc1 hc2 hc3
  have hb : b = c + 3 / 2 := by simp only [c]; ring
  clear_value c
  subst hb
  simp only [OMA.S_mo_151747.trunc, OMA.S_mo_151747.rising, Finset.sum_range_succ,
    Finset.prod_range_succ, Finset.sum_range_zero, Finset.prod_range_zero, Nat.factorial]
  push_cast
  field_simp
  ring
