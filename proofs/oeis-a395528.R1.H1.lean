import OMAReductions.R_oeis_a395528_R1
import Mathlib

open OMA.S_oeis_a395528

theorem OMA.solution : OMA.R_oeis_a395528_R1.H1 := by
  intro hcore n hn
  have hceil : ⌈Real.sqrt n⌉₊ = Nat.sqrt (n - 1) + 1 := by
    set s := Nat.sqrt (n - 1) with hs
    have h1 : s ^ 2 ≤ n - 1 := Nat.sqrt_le' (n - 1)
    have h2 : n - 1 < (s + 1) ^ 2 := Nat.lt_succ_sqrt' (n - 1)
    have h1' : ((s : ℝ)) ^ 2 < (n : ℝ) := by
      have : s ^ 2 < n := by omega
      exact_mod_cast this
    have h2' : (n : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by
      have : n ≤ (s + 1) ^ 2 := by omega
      exact_mod_cast this
    rw [Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor
    · rw [Real.lt_sqrt (Nat.cast_nonneg _)]
      exact h1'
    · calc Real.sqrt n ≤ Real.sqrt (((s : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h2'
        _ = (s : ℝ) + 1 := Real.sqrt_sq (by positivity)
  rw [hceil]
  exact hcore n hn
