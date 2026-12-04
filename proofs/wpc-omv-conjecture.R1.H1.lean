import OMAReductions.R_wpc_omv_conjecture_R1

open OMA.S_wpc_omv_conjecture

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R1.H1 := by
  intro hcore ε hε ⟨alg, T, C, hC, hbd, hsolves⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  have hinv_lt : 1 / ((k : ℝ) + 1) < ε := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hk_pos]
    have h1 : 1 < ε * (k : ℝ) := by
      have := (inv_lt_iff_one_lt_mul₀' hε).mp hk
      linarith
    linarith
  set δ : ℝ := ε - 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := sub_pos.mpr hinv_lt
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C ^ δ⁻¹)
  set N₀ : ℕ := max N₁ 1
  apply hcore k
  refine ⟨alg, T, N₀, ?_, hsolves⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N₁ 1) hn
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hCn : C ≤ (n : ℝ) ^ δ := by
    have hlt : C ^ δ⁻¹ < (n : ℝ) :=
      lt_of_lt_of_le hN₁ (by exact_mod_cast le_trans (le_max_left N₁ 1) hn)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) hlt.le hδ.le
    rwa [← Real.rpow_mul hC.le, inv_mul_cancel₀ hδ.ne', Real.rpow_one] at hpow
  calc (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε) := hbd n hn_pos_nat
    _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (3 - ε) :=
        mul_le_mul_of_nonneg_right hCn (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (δ + (3 - ε)) := (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1)) := by congr 1; dsimp only [δ]; ring
