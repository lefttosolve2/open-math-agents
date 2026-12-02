import OMAStatements.S_mo_253840

theorem OMA.solution : type_of% @OMA.S_mo_253840.main := by
  intro k alpha y halpha hy
  have hsum : (k : ℝ) ≤ ∑ i : Fin k, y i := by
    calc (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin k, y i := Finset.sum_le_sum (fun i _ => hy i)
  have hkpos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  have hsumpos : (0 : ℝ) < 1 + ∑ i : Fin k, y i := by linarith
  have hbase_nonneg : (0 : ℝ) ≤ 1 / (1 + ∑ i : Fin k, y i) := by positivity
  have hrpow_nonneg : (0 : ℝ) ≤ (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2) :=
    Real.rpow_nonneg hbase_nonneg _
  constructor
  · unfold OMA.S_mo_253840.lower OMA.S_mo_253840.f
    have hdiv : 1 / (1 + ∑ i : Fin k, y i) ≤ 1 / (1 + (k : ℝ)) :=
      one_div_le_one_div_of_le hkpos (by linarith)
    have hrpow : (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2) ≤
        (1 / (1 + (k : ℝ))) ^ (alpha / 2) :=
      Real.rpow_le_rpow hbase_nonneg hdiv (by linarith)
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by linarith) (by linarith) (k + 1))
  · unfold OMA.S_mo_253840.f
    have h1 : (1 : ℝ) ≤ (1 + (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2)) ^ (k + 1) :=
      one_le_pow₀ (by linarith)
    exact div_le_one_of_le₀ h1 (by linarith)
