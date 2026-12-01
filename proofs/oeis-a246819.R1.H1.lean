import OMAReductions.R_oeis_a246819_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a246819_R1.H1 := by
  unfold OMA.R_oeis_a246819_R1.H1
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
  obtain ⟨N, hN⟩ := h k
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have h1 : ((k : ℝ) + 1) * |(OMA.S_oeis_a246819.a n : ℝ)| ≤ (OMA.S_oeis_a246819.p n : ℝ) := by exact_mod_cast hN n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  calc |(OMA.S_oeis_a246819.a n : ℝ)| ≤ 1 / ((k : ℝ) + 1) * (OMA.S_oeis_a246819.p n : ℝ) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hk1]
        linarith [mul_comm ((k : ℝ) + 1) |(OMA.S_oeis_a246819.a n : ℝ)|]
    _ ≤ c * (OMA.S_oeis_a246819.p n : ℝ) := mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _)
