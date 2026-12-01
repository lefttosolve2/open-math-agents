import OMAReductions.R_Erdos455_erdos_455_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos455_erdos_455_R2.H1 := by
  unfold OMA.R_Erdos455_erdos_455_R2.H1
  intro h q hq hp
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := h q hq hp ⌈b⌉₊
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn0 2
  have hk : ((⌈b⌉₊ : ℕ) : ℝ) * (n : ℝ) ^ 2 ≤ (q n : ℝ) := by
    exact_mod_cast hN n (le_of_max_le_left hn)
  rw [le_div_iff₀ hpos]
  calc b * (n : ℝ) ^ 2 ≤ ((⌈b⌉₊ : ℕ) : ℝ) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil b) hpos.le
    _ ≤ (q n : ℝ) := hk
