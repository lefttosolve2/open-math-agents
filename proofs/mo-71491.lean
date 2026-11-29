import OMAStatements.S_mo_71491
import Mathlib

-- Problem mo-71491: counterexample n = 3, p = 23. The only decompositions are 1 + 2 and 2 + 1,
-- and 1^1 * 2^2 = 2^2 * 1^1 = 4 ≡ 27 = 3^3 (mod 23).

theorem OMA.solution : type_of% @OMA.S_mo_71491.main := by
  intro h
  obtain ⟨a, b, ha, hb, hab, hne⟩ := h 3 23 le_rfl (by norm_num)
  have ha3 : a < 3 := by omega
  interval_cases a
  · obtain rfl : b = 2 := by omega
    exact hne (by decide)
  · obtain rfl : b = 1 := by omega
    exact hne (by decide)
