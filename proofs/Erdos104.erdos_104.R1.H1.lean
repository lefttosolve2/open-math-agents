import OMAReductions.R_Erdos104_erdos_104_R1
import Mathlib

open Filter Asymptotics EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R1.H1 := by
  unfold OMA.R_Erdos104_erdos_104_R1.H1
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
  obtain ⟨N, hN⟩ := h (m + 1) (Nat.succ_pos m)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hx0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  rw [Real.norm_natCast, Real.norm_of_nonneg hx0]
  have hb : ((m + 1 : ℕ) : ℝ) * (Erdos104.maxUnitCircleCount n : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast hN n hn
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  push_cast at hb
  have hf : (Erdos104.maxUnitCircleCount n : ℝ) ≤ (n : ℝ) ^ 2 / ((m : ℝ) + 1) := by
    rw [le_div_iff₀ hm1]; linarith
  calc (Erdos104.maxUnitCircleCount n : ℝ) ≤ (n : ℝ) ^ 2 / ((m : ℝ) + 1) := hf
    _ = 1 / ((m : ℝ) + 1) * (n : ℝ) ^ 2 := by ring
    _ ≤ c * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hm.le hx0
