import OMAStatements.S_mo_223661
import Mathlib

open OMA.S_mo_223661

theorem OMA.solution : type_of% @OMA.S_mo_223661.main := by
  intro n l hl he ρ hρ
  have e1 : n + 1 - (l + 1) = n - l := by omega
  have e2 : (n + 1 + (l + 1)) / 2 = (n + l) / 2 + 1 := by omega
  unfold zernike4 zernike2
  rw [if_pos he, e1, if_pos he, e2]
  simp only
  have e3 : ((2 * (n + 1) + 2 : ℕ) : ℝ) = ((2 * n + 4 : ℕ) : ℝ) := by push_cast; ring
  rw [e3]
  push_cast
  rw [show ((n + l) / 2 : ℕ) = (n + l) / 2 from rfl]
  have e4 : ρ ^ (l + 1) = ρ ^ l * ρ := pow_succ ρ l
  rw [e4]
  field_simp
  ring_nf
