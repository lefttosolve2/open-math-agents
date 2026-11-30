import OMAReductions.R_Andrica_andrica_conjecture_R3
import Mathlib

-- READY step Andrica.andrica_conjecture.R3.H1 | PR 116891 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R3.H1 := by
  intro h n
  have hmono := Nat.nth_strictMono Nat.infinite_setOf_prime
  have hlt : n.nth Nat.Prime < (n + 1).nth Nat.Prime := hmono (Nat.lt_succ_self n)
  have hd := h n
  set p := n.nth Nat.Prime with hp
  set q := (n + 1).nth Nat.Prime with hqq
  set d := q - p - 1 with hdd
  have hqe : q = p + 1 + d := by omega
  have hq : (q : ℝ) = p + 1 + d := by rw [hqe]; push_cast; ring
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hs := Real.sq_sqrt hp0
  have hdR : (d : ℝ) ^ 2 < (2 * Real.sqrt p) ^ 2 := by
    rw [mul_pow, hs]; exact_mod_cast hd
  have hd2 : (d : ℝ) < 2 * Real.sqrt p :=
    (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hdR
  have hqlt : (q : ℝ) < (Real.sqrt p + 1) ^ 2 := by nlinarith [hs]
  have hsq : Real.sqrt q < Real.sqrt p + 1 := by
    rw [Real.sqrt_lt' (by positivity)]; exact hqlt
  linarith
