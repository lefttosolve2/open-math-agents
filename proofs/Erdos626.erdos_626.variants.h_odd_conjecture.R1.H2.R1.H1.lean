import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1

open Filter Topology

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1.H1 := by
  intro h m hm hm5 ε hε
  set r := max (m + 1) (Nat.ceil (1 / ε))
  have hrm : m + 1 ≤ r := le_max_left _ _
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hr_ge : 1 / ε ≤ (r : ℝ) := le_trans (Nat.le_ceil (1 / ε)) (by exact_mod_cast le_max_right _ _)
  have hinv_le : (1 : ℝ) / (r : ℝ) ≤ ε := by
    rw [div_le_iff₀ hr_pos]
    have h1 := (div_le_iff₀ hε).mp hr_ge
    linarith
  obtain ⟨N, hN⟩ := h m hm hm5 r hrm
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hpowR : (n : ℝ) ^ (2 * r - (m + 1)) ≤ ((Erdos626.h m n : ℝ)) ^ (r * (m + 1)) := by
    exact_mod_cast hN n hnN
  have hden_pos : (0 : ℝ) < ((r * (m + 1) : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < r * (m + 1))
  have hroot := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg n) _) hpowR
    (by positivity : (0 : ℝ) ≤ 1 / ((r * (m + 1) : ℕ) : ℝ))
  have hlhs : ((n : ℝ) ^ (2 * r - (m + 1))) ^ ((1 : ℝ) / ((r * (m + 1) : ℕ) : ℝ)) =
      (n : ℝ) ^ (2 / ((m : ℝ) + 1) - 1 / (r : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    have hle2 : m + 1 ≤ 2 * r := by omega
    rw [Nat.cast_sub hle2]
    push_cast
    field_simp [hr_pos.ne', hm1_pos.ne']
  have hrhs : (((Erdos626.h m n : ℝ)) ^ (r * (m + 1))) ^ ((1 : ℝ) / ((r * (m + 1) : ℕ) : ℝ)) =
      (Erdos626.h m n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hden_pos.ne', Real.rpow_one]
  rw [hlhs, hrhs] at hroot
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hnge1 (by linarith)) hroot
