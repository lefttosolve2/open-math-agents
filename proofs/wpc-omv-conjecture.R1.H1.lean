import OMAReductions.R_wpc_omv_conjecture_R1

-- Step wpc-omv-conjecture.R1.H1: hypothesis H1 of reduction wpc-omv-conjecture.R1
-- Credit: @ryanchard

open OMA.S_wpc_omv_conjecture Filter

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R1.H1 := by
  intro hk ε hε ⟨alg, T, C, hC, hT, hsolve⟩
  obtain ⟨k, hkε⟩ := exists_nat_one_div_lt hε
  set δ : ℝ := ε - 1 / ((k : ℝ) + 1) with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hev : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop C)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine hk k ⟨alg, T, max N 1, ?_, hsolve⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsplit : (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1)) = (n : ℝ) ^ (3 - ε) * (n : ℝ) ^ δ := by
    rw [← Real.rpow_add hnpos]
    congr 1
    rw [hδdef]
    ring
  rw [hsplit]
  calc (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε) := hT n (by omega)
    _ = (n : ℝ) ^ (3 - ε) * C := by ring
    _ ≤ (n : ℝ) ^ (3 - ε) * (n : ℝ) ^ δ :=
        mul_le_mul_of_nonneg_left (hN n hnN) (Real.rpow_nonneg hnpos.le _)
