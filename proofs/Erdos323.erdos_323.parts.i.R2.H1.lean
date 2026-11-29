import OMAReductions.R_Erdos323_erdos_323_parts_i_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_i_R2.H1 := by
  intro hcore k hk ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  obtain ⟨C, N₀, hb⟩ := hcore k hk (m + 1) (Nat.succ_pos m)
  have hkR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hkε : 1 / ((m + 1 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hkR]
    have := (div_lt_iff₀ hε).mp hm
    push_cast; nlinarith
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  rw [eventually_atTop]
  refine ⟨max N₀ 1, fun x hx => ?_⟩
  have hN0 : N₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast le_trans (le_max_right _ _) hx
  have hxp : (0 : ℝ) < x := by linarith
  have hF0 : (0 : ℝ) ≤ (Erdos323.f k k x : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hxp.le _), Real.norm_of_nonneg hF0]
  set a : ℝ := 1 - 1 / ((m + 1 : ℕ) : ℝ) with ha
  have e : ((x : ℝ) ^ a) ^ (m + 1) * (x : ℝ) = (x : ℝ) ^ (m + 1) := by
    rw [← Real.rpow_natCast ((x : ℝ) ^ a), ← Real.rpow_mul hxp.le]
    nth_rewrite 2 [← Real.rpow_one (x : ℝ)]
    rw [← Real.rpow_add hxp, ← Real.rpow_natCast (x : ℝ) (m + 1)]
    congr 1
    rw [ha]; push_cast; field_simp; try ring
  have hb' : (x : ℝ) ^ (m + 1) ≤ (C : ℝ) ^ (m + 1) * (Erdos323.f k k x : ℝ) ^ (m + 1) * x := by
    exact_mod_cast hb x hN0
  have hroot : (x : ℝ) ^ a ≤ (C : ℝ) * (Erdos323.f k k x : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have h2 := pow_lt_pow_left₀ hlt (by positivity) (by omega : m + 1 ≠ 0)
    have h3 := mul_lt_mul_of_pos_right h2 hxp
    rw [e, mul_pow] at h3
    linarith
  have hmono : (x : ℝ) ^ (1 - ε) ≤ (x : ℝ) ^ a :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by rw [ha]; linarith)
  linarith
