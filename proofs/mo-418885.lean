import OMAStatements.S_mo_418885
import Mathlib

/-!
Chain rule: s ↦ s/d has derivative 1/d, the log of it has derivative (1/d)/(r/d) = 1/r at r
(where r/d > 0), and dividing by 2π gives 1/(2πr).
-/

theorem OMA.solution : type_of% @OMA.S_mo_418885.main := by
  intro r d hd hdr
  have hne : r / d ≠ 0 := (div_pos (by linarith) hd).ne'
  have h := (((hasDerivAt_id' (x := r)).div_const d).log hne).div_const (2 * Real.pi)
  have e : 1 / d / (r / d) / (2 * Real.pi) = 1 / (2 * Real.pi * r) := by
    rw [div_div_div_cancel_right₀ hd.ne', div_div, mul_comm]
  rw [e] at h
  exact h
