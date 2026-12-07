import OMAStatements.S_mo_194606
import Mathlib

/-!
# Counterexample to p_n# ≤ n^n (MathOverflow 194606)

Disproves `primorial (Nat.nth Nat.Prime (n - 1)) ≤ n ^ n` for `n ≥ 4` at `n = 13`:
`Nat.nth Nat.Prime 12 = 41` (via `Nat.count_eq_card_filter_range` and `Nat.nth_count`)
and `primorial 41 = 304250263527210 > 302875106592253 = 13 ^ 13` by `decide`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194606.main) := by
  intro h
  have h13 := h 13 (by omega)
  have hcnt : Nat.count Nat.Prime 41 = 12 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  have hnth : Nat.nth Nat.Prime 12 = 41 := by
    rw [← hcnt]
    exact Nat.nth_count (by decide : Nat.Prime 41)
  rw [show 13 - 1 = 12 by omega, hnth] at h13
  have hprim : 13 ^ 13 < primorial 41 := by
    rw [primorial]
    decide
  omega
