import OMAReductions.R_Erdos929_erdos_929_parts_ii_R2
import Mathlib

-- Step Erdos929.erdos_929.parts.ii.R2.H1: hypothesis H1 of reduction Erdos929.erdos_929.parts.ii.R2
-- Credit: @ryanchard

open Filter

theorem OMA.solution : OMA.R_Erdos929_erdos_929_parts_ii_R2.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hinv : 1 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hmR]
    rw [div_lt_iff₀ hε] at hm
    linarith
  filter_upwards [h m hm0, eventually_ge_atTop 1] with k hk hk1
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have step1 : (k : ℝ) ^ (1 - ε) ≤ (k : ℝ) ^ (1 - 1 / (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hkR (by linarith)
  refine step1.trans ?_
  have hpow : ((k : ℝ) ^ (1 - 1 / (m : ℝ))) ^ m = (k : ℝ) ^ (m - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0, ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    field_simp
    push_cast
    ring
  have hcast : (k : ℝ) ^ (m - 1) ≤ (Erdos929.S k : ℝ) ^ m := by exact_mod_cast hk
  rw [← hpow] at hcast
  exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hcast
