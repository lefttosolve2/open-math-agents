import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R3
import Mathlib

-- READY step BurningNumberConjecture.burning_number_conjecture.R3.H1 | PR 116923 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_BurningNumberConjecture_burning_number_conjecture_R3.H1 := by
  intro h V _ G hG
  have hb := h G hG
  haveI : Nonempty V := hG.nonempty
  have hn : 0 < Fintype.card V := Fintype.card_pos
  refine hb.trans ?_
  set n := Fintype.card V
  have hs : (Nat.sqrt (n - 1)) ^ 2 < n := by
    have := Nat.sqrt_le' (n - 1); omega
  have hlt : ((Nat.sqrt (n - 1) : ℕ) : ℝ) < Real.sqrt n := by
    rw [Real.lt_sqrt (by positivity)]; exact_mod_cast hs
  have : Nat.sqrt (n - 1) < ⌈Real.sqrt n⌉₊ := Nat.lt_ceil.mpr hlt
  omega
