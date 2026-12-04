import OMAReductions.R_wpc_omv_conjecture_R1

open OMA.S_wpc_omv_conjecture

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R1.H1 := by
  intro h ε hε ⟨alg, T, C, hC, hbound, hsolves⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfrac_lt : (1 : ℝ) / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hk1_pos]
    have h1 := (div_lt_iff₀ hε).mp hk
    linarith
  set δ : ℝ := ε - 1 / ((k : ℝ) + 1)
  have hδ_pos : 0 < δ := by linarith
  set N₀ : ℕ := max 1 (Nat.ceil (C ^ (1 / δ)))
  apply h k
  refine ⟨alg, T, N₀, ?_, hsolves⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hC_le : C ≤ (n : ℝ) ^ δ := by
    have h1 : C ^ (1 / δ) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right 1 _) hn)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) h1 hδ_pos.le
    rw [← Real.rpow_mul hC.le, one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at h2
    exact h2
  calc
    (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε) := hbound n (by omega)
    _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (3 - ε) := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (δ + (3 - ε)) := (Real.rpow_add hn_pos δ (3 - ε)).symm
    _ = (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1)) := by congr 1; simp only [δ]; ring
