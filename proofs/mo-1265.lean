import OMAStatements.S_mo_1265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  intro k hk
  rintro ⟨m, hm⟩
  have hlow : (2*k+1)^2 < 2*k*(2*k+3) := by nlinarith
  have hhigh : 2*k*(2*k+3) < (2*k+2)^2 := by nlinarith
  rw [hm] at hlow hhigh
  have hl : 2*k+1 < m := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) hlow
  exact (not_lt_of_ge (Nat.pow_le_pow_left (show 2*k+2 ≤ m by omega) 2)) hhigh
