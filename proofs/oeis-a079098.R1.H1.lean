import OMAReductions.R_oeis_a079098_R1
import Mathlib

open OMA.S_oeis_a079098

theorem OMA.solution : OMA.R_oeis_a079098_R1.H1 := by
  intro hcore i hi
  have hc := hcore i hi
  unfold prime at hc ⊢
  set a : ℕ := Nat.nth Nat.Prime (i - 1) with ha
  set b : ℕ := Nat.nth Nat.Prime (i + 1 - 1) with hb
  have hab : a < b := Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  have hcast : (((b - a - 1 : ℕ) : ℝ)) = (b : ℝ) - a - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hab.le]; push_cast; ring
  have hcR : ((b : ℝ) - a - 1) ^ 2 < 4 * (a : ℝ) := by
    rw [← hcast]; exact_mod_cast hc
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hsa := Real.sq_sqrt ha0
  have hs0 : 0 ≤ Real.sqrt (a : ℝ) := Real.sqrt_nonneg _
  have hg0 : (0 : ℝ) ≤ (b : ℝ) - a - 1 := by
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    linarith
  have hg : (b : ℝ) - a - 1 < 2 * Real.sqrt (a : ℝ) := by
    by_contra h
    push_neg at h
    have := mul_le_mul h h (by positivity) hg0
    nlinarith
  have hlt : Real.sqrt (b : ℝ) < 1 + Real.sqrt (a : ℝ) := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  linarith
