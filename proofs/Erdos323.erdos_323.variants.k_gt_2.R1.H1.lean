import OMAReductions.R_Erdos323_erdos_323_variants_k_gt_2_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1.H1 := by
  unfold OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1.H1
  intro h k hk
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
  obtain ⟨N, hN⟩ := h k hk (m + 1) (Nat.succ_pos m)
  filter_upwards [Filter.eventually_ge_atTop N] with x hx
  rw [Real.norm_natCast, Real.norm_natCast]
  have hb : ((m + 1 : ℕ) : ℝ) * (Erdos323.f k k x : ℝ) ≤ (x : ℝ) := by exact_mod_cast hN x hx
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg _
  push_cast at hb
  have hf : (Erdos323.f k k x : ℝ) ≤ (x : ℝ) / ((m : ℝ) + 1) := by
    rw [le_div_iff₀ hm1]; linarith
  calc (Erdos323.f k k x : ℝ) ≤ (x : ℝ) / ((m : ℝ) + 1) := hf
    _ = 1 / ((m : ℝ) + 1) * (x : ℝ) := by ring
    _ ≤ c * (x : ℝ) := mul_le_mul_of_nonneg_right hm.le hx0
