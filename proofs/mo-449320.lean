import OMAStatements.S_mo_449320

open OMA.S_mo_449320 in
theorem OMA.solution : type_of% @OMA.S_mo_449320.main := by
  refine ⟨fun n => (if Even n then (1 : ℝ) else 2) • (1 : Matrix (Cols n) (Cols n) ℝ),
    fun n => 1, ?_, ?_, ?_⟩
  · intro n
    have hc : (0 : ℝ) < if Even n then (1 : ℝ) else 2 := by split_ifs <;> norm_num
    refine ⟨Matrix.PosDef.one.smul hc, Matrix.PosDef.one, ?_⟩
    intro i j hij
    simp [Matrix.one_apply_ne hij]
  · intro n F hF
    unfold statistic
    have h1 : F * ((if Even n then (1 : ℝ) else 2) • (1 : Matrix (Cols n) (Cols n) ℝ)) * F.transpose
        = (if Even n then (1 : ℝ) else 2) • (F * F.transpose) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [h1, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hF, Matrix.trace_smul,
      Matrix.trace_one]
    simp only [Fintype.card_fin, smul_eq_mul]
    have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at this ⊢
    field_simp
  · rintro ⟨l, hl⟩
    have he : Filter.Tendsto (fun k : ℕ => (1 : ℝ)) Filter.atTop (nhds l) := by
      have := hl.comp (Filter.tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num) : Filter.Tendsto (fun k : ℕ => 2 * k) Filter.atTop Filter.atTop)
      refine this.congr ?_
      intro k
      simp
    have ho : Filter.Tendsto (fun k : ℕ => (2 : ℝ)) Filter.atTop (nhds l) := by
      have h2 : Filter.Tendsto (fun k : ℕ => 2 * k + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun k => by simp only [id]; omega) Filter.tendsto_id
      have := hl.comp h2
      refine this.congr ?_
      intro k
      simp
    have e1 := tendsto_nhds_unique he tendsto_const_nhds
    have e2 := tendsto_nhds_unique ho tendsto_const_nhds
    rw [e1] at e2
    norm_num at e2
