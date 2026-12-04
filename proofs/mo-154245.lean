import OMAStatements.S_mo_154245

open Filter MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_154245.main := by
  intro Ω _ P _ X m c hc0 hc1 hIndep hIdent _ hMem hMean hVar
  have hRowIndep : ∀ n, iIndepFun (fun j : Fin (n + 1) ↦ X n j) P := fun n ↦
    hIndep.precomp (g := fun j : Fin (n + 1) ↦ (⟨n, j⟩ : Σ k, Fin (k + 1)))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  have hMem_row : ∀ n, MemLp (OMA.S_mo_154245.rowAverage X n) 2 P := fun n ↦
    (memLp_finsetSum Finset.univ fun j _ ↦ hMem n j).const_mul ((↑(n + 1) : ℝ)⁻¹)
  have hMean_row : ∀ n, ∫ ω, OMA.S_mo_154245.rowAverage X n ω ∂P = m := fun n ↦ by
    simp only [OMA.S_mo_154245.rowAverage, integral_const_mul]
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hMem n j).integrable one_le_two]
    simp only [hMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hVar_row : ∀ n,
      variance (OMA.S_mo_154245.rowAverage X n) P = ((↑(n + 1) : ℝ) ^ c - 1) / ↑(n + 1) :=
    fun n ↦ by
      have hsum : (fun ω ↦ ∑ j : Fin (n + 1), X n j ω) = ∑ j : Fin (n + 1), X n j := by
        ext ω; simp
      change variance (fun ω ↦ (↑(n + 1) : ℝ)⁻¹ * ∑ j : Fin (n + 1), X n j ω) P = _
      rw [variance_const_mul, hsum, IndepFun.variance_sum]
      · simp_rw [fun j ↦ (hIdent n j).variance_eq, hVar n]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn : (↑(n + 1) : ℝ) ≠ 0 := by positivity
        field_simp [hn]
      · exact fun j _ ↦ hMem n j
      · exact fun i _ j _ hij ↦ (hRowIndep n).indepFun hij
  have hVar_tendsto :
      Tendsto (fun n ↦ variance (OMA.S_mo_154245.rowAverage X n) P) atTop (nhds 0) := by
    have h_rpow : Tendsto (fun n : ℕ ↦ (↑(n + 1) : ℝ) ^ (c - 1)) atTop (nhds 0) := by
      simpa [neg_sub, Function.comp_def] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr hc1)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rpow
      (fun n ↦ variance_nonneg _ _) fun n ↦ ?_
    rw [hVar_row n, Real.rpow_sub (by positivity), Real.rpow_one]
    exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)
  have hInMeas : TendstoInMeasure P (OMA.S_mo_154245.rowAverage X) atTop (fun _ ↦ m) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have h_top : Tendsto
        (fun n ↦ ENNReal.ofReal (variance (OMA.S_mo_154245.rowAverage X n) P / ε ^ 2))
        atTop (nhds 0) := by
      have h_div : Tendsto (fun n ↦ variance (OMA.S_mo_154245.rowAverage X n) P / ε ^ 2)
          atTop (nhds 0) := by
        simpa using hVar_tendsto.div_const (ε ^ 2)
      simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h_div
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_top
      (fun _ ↦ zero_le) fun n ↦ ?_
    simpa [Real.dist_eq, hMean_row n] using meas_ge_le_variance_div_sq (hMem_row n) hε
  exact hInMeas.tendstoInDistribution fun n ↦ (hMem_row n).aemeasurable
