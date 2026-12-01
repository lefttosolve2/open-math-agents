import OMAReductions.R_Erdos1087_erdos_1087_R3
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R3.H1 := by
  intro hcore ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  obtain ⟨C, N₀, hb⟩ := hcore (m + 1) (Nat.succ_pos m)
  have hkR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hkε : 1 / ((m + 1 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hkR]
    have := (div_lt_iff₀ hε).mp hm
    push_cast; nlinarith
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  rw [eventually_atTop]
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hN0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hNn : (0 : ℝ) ≤ n := by linarith
  have hF0 : (0 : ℝ) ≤ (Erdos1087.f n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hF0, Real.norm_of_nonneg (Real.rpow_nonneg hNn _)]
  have e : ((C : ℝ) * (n : ℝ) ^ (3 + 1 / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) =
      (C : ℝ) ^ (m + 1) * (n : ℝ) ^ (3 * (m + 1) + 1) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 + 1 / ((m + 1 : ℕ) : ℝ))), ← Real.rpow_mul hNn]
    have h1 : (3 + 1 / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) = ((3 * (m + 1) + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; try ring
    rw [h1, Real.rpow_natCast]
  have hb' : (Erdos1087.f n : ℝ) ^ (m + 1) ≤ (C : ℝ) ^ (m + 1) * (n : ℝ) ^ (3 * (m + 1) + 1) := by
    exact_mod_cast hb n hN0
  have hroot : (Erdos1087.f n : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ (3 + 1 / ((m + 1 : ℕ) : ℝ)) := by
    by_contra hlt
    push_neg at hlt
    have h2 := pow_lt_pow_left₀ hlt (by positivity) (by omega : m + 1 ≠ 0)
    rw [e] at h2
    linarith
  have hmono : (n : ℝ) ^ (3 + 1 / ((m + 1 : ℕ) : ℝ)) ≤ (n : ℝ) ^ (3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  calc (Erdos1087.f n : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ (3 + 1 / ((m + 1 : ℕ) : ℝ)) := hroot
    _ ≤ (C : ℝ) * (n : ℝ) ^ (3 + ε) := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
