import OMAReductions.R_oeis_a014201_R1_H2_R1

open Asymptotics Filter OMA.S_oeis_a014201

theorem OMA.solution : OMA.R_oeis_a014201_R1_H2_R1.H1 := by
  intro h ε hε _
  set k := max 1 (Nat.ceil (1 / ε))
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge : 1 / ε ≤ (k : ℝ) := le_trans (Nat.le_ceil (1 / ε)) (by exact_mod_cast le_max_right 1 _)
  have hinv_le : (1 : ℝ) / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk_pos]
    have h1 := (div_le_iff₀ hε).mp hk_ge
    linarith
  obtain ⟨N, hN⟩ := h k hk1
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have h4k_pos : (0 : ℝ) < ((4 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * k)
  have hpow := hN n hnN
  have hroot := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hpow
    (by positivity : (0 : ℝ) ≤ 1 / ((4 * k : ℕ) : ℝ))
  have hlhs : (|(a n : ℝ) - 2 * (Real.pi / Real.sqrt 3) * n| ^ (4 * k)) ^ ((1 : ℝ) / ((4 * k : ℕ) : ℝ)) =
      |(a n : ℝ) - 2 * (Real.pi / Real.sqrt 3) * n| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel h4k_pos.ne', Real.rpow_one]
  have hrhs : ((n : ℝ) ^ (k + 4)) ^ ((1 : ℝ) / ((4 * k : ℕ) : ℝ)) =
      (n : ℝ) ^ ((1 : ℝ) / 4 + 1 / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    push_cast
    field_simp [hk_pos.ne']
  rw [hlhs, hrhs] at hroot
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), one_mul]
  exact le_trans hroot (Real.rpow_le_rpow_of_exponent_le hnge1 (by linarith))
