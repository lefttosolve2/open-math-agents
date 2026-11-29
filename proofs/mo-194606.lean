import OMAStatements.S_mo_194606
import Mathlib

/-!
# Disproof of mo-194606: p_n# ≤ n^n fails at n = 13

AI-assisted (Claude).
Credit: @timlantin
Source: https://mathoverflow.net/questions/194606 (MO 194606)

Counterexample n = 13: p_13 = 41 and 41# = 304250263527210 > 13^13 = 302875106592253.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194606.main) := by
  intro h
  have h13 := h 13 (by norm_num)
  have hc : Nat.count Nat.Prime 41 = 12 := by decide +kernel
  have hp : Nat.nth Nat.Prime 12 = 41 := by
    rw [← hc]; exact Nat.nth_count (by norm_num)
  have hq : primorial 41 = 304250263527210 := by decide +kernel
  rw [show 13 - 1 = 12 from rfl, hp, hq] at h13
  norm_num at h13
