import OMAReductions.R_Andrica_andrica_conjecture_R2_H2_R1
import Mathlib

/-!
# Andrica.andrica_conjecture.R2.H2.R1.H1: the squared integer gap bound gives Andrica's inequality

With p < q consecutive primes and g = q - p ≥ 1: (g - 1)^2 < 4p gives g - 1 < 2 √p, so
q = p + g < (√p + 1)^2 and √q < √p + 1.
-/

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R2_H2_R1.H1 := by
  intro h n hn
  have hb := h n hn
  set p := n.nth Nat.Prime with hp
  set q := (n + 1).nth Nat.Prime with hq
  have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self n)
  have hR : (((q - p - 1 : ℕ) : ℝ)) ^ 2 < 4 * (p : ℝ) := by exact_mod_cast hb
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hR
  push_cast at hR
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hs := Real.sq_sqrt hp0
  have hsp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hpqR : (p : ℝ) < q := by exact_mod_cast hpq
  -- q - p - 1 < 2 √p
  have hlt : (q : ℝ) - p - 1 < 2 * Real.sqrt p := by
    by_contra hc
    push_neg at hc
    have h2 : (2 * Real.sqrt p) ^ 2 ≤ ((q : ℝ) - p - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hc 2
    nlinarith
  have hq' : Real.sqrt q < Real.sqrt p + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  linarith
