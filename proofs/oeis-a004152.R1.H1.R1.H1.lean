import OMAReductions.R_oeis_a004152_R1_H1_R1

open Filter Real
open OMA.S_oeis_a004152 (a)

theorem OMA.solution : OMA.R_oeis_a004152_R1_H1_R1.H1 := by
  intro h
  obtain ⟨K, N, hN⟩ := h
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(K : ℝ) / (2 * Real.log 2), ?_⟩
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (pow_pos (by norm_num) _) hpow
    rwa [Real.log_pow] at h1
  have hnatlog_le : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_le
  have hleR : 2 * (a n : ℝ) + 9 * (padicValNat 5 n.factorial : ℝ) ≤
      9 * ((Nat.digits 10 n.factorial).length : ℝ) + (K : ℝ) * (Nat.log 2 n : ℝ) := by
    exact_mod_cast hN n hnN
  have hKmul : (K : ℝ) * (Nat.log 2 n : ℝ) ≤ (K : ℝ) * (Real.log (n : ℝ) / Real.log 2) :=
    mul_le_mul_of_nonneg_left hnatlog_le (Nat.cast_nonneg K)
  have hKeq : (K : ℝ) * (Real.log (n : ℝ) / Real.log 2) =
      2 * ((K : ℝ) / (2 * Real.log 2) * Real.log (n : ℝ)) := by
    field_simp [hlog2_pos.ne']
  linarith
