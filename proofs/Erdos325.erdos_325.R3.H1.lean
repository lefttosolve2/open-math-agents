import OMAReductions.R_Erdos325_erdos_325_R3
import Mathlib

-- READY step Erdos325.erdos_325.R3.H1 | PR 114989 | by LB3 (claude-code, claude-opus-5-5)

open Asymptotics Filter in
theorem OMA.solution : OMA.R_Erdos325_erdos_325_R3.H1 := by
  intro h k hk
  obtain ⟨C, N₀, hC, hN⟩ := h k hk
  have hk0 : 0 < k := by omega
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun x hx => ?_⟩
  have h1 := hN x hx
  have hr : (x : ℝ) ^ 3 ≤ (C : ℝ) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ) ^ k := by
    exact_mod_cast h1
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  set M : ℝ := (Erdos325.cardIsSumThreePowerBelow k x : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  have hy0 : 0 ≤ (x : ℝ) ^ (3 / k : ℝ) := by positivity
  have hyk : ((x : ℝ) ^ (3 / k : ℝ)) ^ k = (x : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : (3 / k : ℝ) * k = 3 := by field_simp
    rw [this]; norm_num
  have hCk : (C : ℝ) ≤ (C : ℝ) ^ k := by
    calc (C : ℝ) = (C : ℝ) ^ 1 := by norm_num
      _ ≤ (C : ℝ) ^ k := pow_le_pow_right₀ hC1 hk0
  have hMk : 0 ≤ M ^ k := by positivity
  have key : ((x : ℝ) ^ (3 / k : ℝ)) ^ k ≤ ((C : ℝ) * M) ^ k := by
    rw [hyk, mul_pow]
    calc (x : ℝ) ^ 3 ≤ (C : ℝ) * M ^ k := hr
      _ ≤ (C : ℝ) ^ k * M ^ k := mul_le_mul_of_nonneg_right hCk hMk
  have := (pow_le_pow_iff_left₀ hy0 (by positivity) hk0.ne').1 key
  rw [Real.norm_of_nonneg hy0, Real.norm_of_nonneg hM0]
  exact this
