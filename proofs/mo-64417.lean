import OMAStatements.S_mo_64417

open OMA.S_mo_64417
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_64417.main := by
  intro n A z hz
  obtain ⟨x, hx0, hx⟩ := hz
  let u : Space n := (↑(‖x‖⁻¹) : ℂ) • x
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  have hau : A u = z • u := by
    dsimp only [u]
    rw [map_smul, hx, smul_comm]
  have hzmem : z ∈ numericalRange A := by
    refine ⟨u, hu, ?_⟩
    simp [hau, inner_self_eq_norm_sq_to_K, hu]
  have hbound : ∀ w ∈ numericalRange A, ‖w‖ ≤ ‖A‖ := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := hw
    simpa [hv] using (norm_inner_le_norm v (A v)).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg v))
  let e : ℂ := if z = 0 then 1 else (↑(‖z‖⁻¹) : ℂ) * z
  have he : ‖e‖ = 1 := by
    by_cases h : z = 0
    · simp [e, h]
    · simp [e, h]
  have hze : (↑‖z‖ : ℂ) * e = z := by
    by_cases h : z = 0
    · simp [e, h]
    · simp [e, h]
  have hout (ε : ℝ) (hε : 0 < ε) :
      (↑(‖A‖ + ε) : ℂ) * e ∉ numericalRange A := by
    intro h
    have h' := hbound _ h
    rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at h'
    linarith
  have hproper : numericalRange A ≠ Set.univ := by
    intro h
    exact hout 1 one_pos (h.symm ▸ Set.mem_univ _)
  obtain ⟨w, hw, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hzmem hproper
  refine (Metric.infDist_le_dist_of_mem hw).trans ?_
  rw [← hdist]
  apply le_of_forall_pos_le_add
  intro ε hε
  refine (Metric.infDist_le_dist_of_mem (hout ε hε)).trans ?_
  rw [dist_eq_norm]
  conv_lhs => arg 1; lhs; rw [← hze]
  rw [← sub_mul, norm_mul, he, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hbound z hzmem])]
  linarith
