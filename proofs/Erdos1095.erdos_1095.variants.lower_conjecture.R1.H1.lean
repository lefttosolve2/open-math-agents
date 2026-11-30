import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_conjecture_R1
import Mathlib

open Real Filter

theorem OMA.solution : OMA.R_Erdos1095_erdos_1095_variants_lower_conjecture_R1.H1 := by
  rintro ⟨C, K, hC, hK⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCpos : (0:ℝ) < C := by exact_mod_cast hC
  refine ⟨Real.log 2 ^ 2 / C, by positivity, ?_⟩
  rw [eventually_atTop]
  refine ⟨max K 4, fun k hk => ?_⟩
  have hkK : K ≤ k := le_trans (le_max_left _ _) hk
  have hk4 : 4 ≤ k := le_trans (le_max_right _ _) hk
  have hb := hK k hkK
  have hLk : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hLg : 1 ≤ Nat.log 2 (Erdos1095.g k) := by
    by_contra h
    push_neg at h
    have : Nat.log 2 (Erdos1095.g k) = 0 := by omega
    rw [this] at hb
    simp at hb
    omega
  have hg0 : Erdos1095.g k ≠ 0 := by
    intro h; rw [h] at hLg; simp at hLg
  have hgpos : (0:ℝ) < Erdos1095.g k := by exact_mod_cast Nat.pos_of_ne_zero hg0
  have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlk : 0 < Real.log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hlog_g : (Nat.log 2 (Erdos1095.g k) : ℝ) * Real.log 2 ≤ Real.log (Erdos1095.g k) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 hg0
  have hlog_k : (Nat.log 2 k : ℝ) * Real.log 2 ≤ Real.log k := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have hbR : (k : ℝ) ≤ C * (Nat.log 2 (Erdos1095.g k) : ℝ) * (Nat.log 2 k : ℝ) := by
    exact_mod_cast hb
  rw [ge_iff_le, ← Real.exp_log hgpos, Real.exp_le_exp, div_le_iff₀ hlk]
  have h1 : Real.log 2 ^ 2 / C * k ≤
      ((Nat.log 2 (Erdos1095.g k) : ℝ) * Real.log 2) * ((Nat.log 2 k : ℝ) * Real.log 2) := by
    calc Real.log 2 ^ 2 / C * k ≤ Real.log 2 ^ 2 / C *
          (C * (Nat.log 2 (Erdos1095.g k) : ℝ) * (Nat.log 2 k : ℝ)) :=
          mul_le_mul_of_nonneg_left hbR (by positivity)
      _ = _ := by field_simp
  have h2 : ((Nat.log 2 (Erdos1095.g k) : ℝ) * Real.log 2) * ((Nat.log 2 k : ℝ) * Real.log 2) ≤
      Real.log (Erdos1095.g k) * Real.log k :=
    mul_le_mul hlog_g hlog_k (by positivity) (le_trans (by positivity) hlog_g)
  linarith
