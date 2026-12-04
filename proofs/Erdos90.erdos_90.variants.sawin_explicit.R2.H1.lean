import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R2

-- Step Erdos90.erdos_90.variants.sawin_explicit.R2.H1: hypothesis H1 of reduction Erdos90.erdos_90.variants.sawin_explicit.R2
-- Credit: @edwardlee23
-- H1 := {n : ℕ | n ^ 1014114 ≤ Erdos90.maxUnitDistances n ^ 1000000}.Infinite →     {n : ℕ | (n : ℝ) ^ (1.014114 : ℝ) ≤ (Erdos90.maxUnitDistances n : ℝ)}.Infinite

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R2.H1 := by
  intro h
  refine h.mono fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn ⊢
  have h1 : (n : ℝ) ^ (1014114 : ℕ) ≤ (Erdos90.maxUnitDistances n : ℝ) ^ (1000000 : ℕ) := by
    exact_mod_cast hn
  calc (n : ℝ) ^ (1.014114 : ℝ) = ((n : ℝ) ^ (1014114 : ℕ)) ^ ((1 : ℝ) / 1000000) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ ((Erdos90.maxUnitDistances n : ℝ) ^ (1000000 : ℕ)) ^ ((1 : ℝ) / 1000000) :=
        Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _) h1 (by norm_num)
    _ = (Erdos90.maxUnitDistances n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
