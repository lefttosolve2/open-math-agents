import OMAStatements.S_mo_449320

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_449320.main := by
  classical
  refine ⟨fun n => (if Even n then (1:ℝ) else 2) • (1 : Matrix (OMA.S_mo_449320.Cols n) (OMA.S_mo_449320.Cols n) ℝ),
    fun n => (1 : Matrix (OMA.S_mo_449320.Cols n) (OMA.S_mo_449320.Cols n) ℝ), ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, Matrix.PosDef.one, ?_⟩
    · have hc : (0:ℝ) < (if Even n then (1:ℝ) else 2) := by split_ifs <;> norm_num
      simpa using (Matrix.PosDef.one (n := OMA.S_mo_449320.Cols n) (R := ℝ)).smul hc
    · intro i j hij
      simp [Matrix.one_apply_ne hij]
  · intro n F hF
    have hF' : IsUnit (F * Fᵀ) := (Matrix.isUnit_iff_isUnit_det _).2 hF
    unfold OMA.S_mo_449320.statistic
    simp only [Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.mul_nonsing_inv _ (by simpa using hF)]
    have hn : ((n:ℝ) + 1) ≠ 0 := by positivity
    split_ifs <;> simp [Matrix.trace_one, Matrix.trace_smul] <;> field_simp <;> try exact hn
  · rintro ⟨l, hl⟩
    have h1 : Filter.Tendsto (fun k : ℕ => (if Even (2*k) then (1:ℝ) else 2)) Filter.atTop (nhds l) :=
      hl.comp (Filter.tendsto_id.const_mul_atTop' (by norm_num))
    have h2 : Filter.Tendsto (fun k : ℕ => (if Even (2*k+1) then (1:ℝ) else 2)) Filter.atTop (nhds l) :=
      hl.comp (by
        refine Filter.tendsto_atTop_mono (fun k => ?_) (Filter.tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
        simp)
    have e1 : (fun k : ℕ => (if Even (2*k) then (1:ℝ) else 2)) = fun _ => 1 := by
      funext k; simp
    have e2 : (fun k : ℕ => (if Even (2*k+1) then (1:ℝ) else 2)) = fun _ => 2 := by
      funext k; simp
    rw [e1] at h1; rw [e2] at h2
    have a := tendsto_nhds_unique h1 tendsto_const_nhds
    have b := tendsto_nhds_unique h2 tendsto_const_nhds
    have : (1:ℝ) = 2 := by rw [← a, b]
    norm_num at this
