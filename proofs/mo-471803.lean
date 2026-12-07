import OMAStatements.S_mo_471803

open Filter Topology

namespace OMA.S_mo_471803_Proof

private lemma lipschitzWith_one_add_abs : LipschitzWith 1 (fun x : ℝ => 1 + |x|) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_add_left_eq_sub]
  exact abs_abs_sub_abs_le_abs_sub x y

private lemma not_differentiableAt_sq_one_add_abs :
    ¬ DifferentiableAt ℝ (fun x : ℝ => (1 + |x|) ^ 2) 0 := by
  intro hdiff
  set L := deriv (fun x : ℝ => (1 + |x|) ^ 2) 0
  have hL : HasDerivAt (fun x : ℝ => (1 + |x|) ^ 2) L 0 := hdiff.hasDerivAt
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • ((1 + |t|) ^ 2 - (1 + |(0 : ℝ)|) ^ 2))
      (𝓝[≠] 0) (𝓝 L) := by
    simpa [zero_add] using hL.tendsto_slope_zero
  have hright : Tendsto (fun t : ℝ => t⁻¹ • ((1 + |t|) ^ 2 - (1 + |(0 : ℝ)|) ^ 2))
      (𝓝[>] 0) (𝓝 L) :=
    hslope.mono_left (nhdsWithin_mono 0 (fun t (ht : 0 < t) => ne_of_gt ht))
  have hleft : Tendsto (fun t : ℝ => t⁻¹ • ((1 + |t|) ^ 2 - (1 + |(0 : ℝ)|) ^ 2))
      (𝓝[<] 0) (𝓝 L) :=
    hslope.mono_left (nhdsWithin_mono 0 (fun t (ht : t < 0) => ne_of_lt ht))
  have hright_val : Tendsto (fun t : ℝ => (2 : ℝ) + t) (𝓝[>] 0) (𝓝 2) := by
    have hc : Continuous (fun t : ℝ => (2 : ℝ) + t) := continuous_const.add continuous_id
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hleft_val : Tendsto (fun t : ℝ => (-2 : ℝ) + t) (𝓝[<] 0) (𝓝 (-2)) := by
    have hc : Continuous (fun t : ℝ => (-2 : ℝ) + t) := continuous_const.add continuous_id
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hright_eq : Tendsto (fun t : ℝ => t⁻¹ • ((1 + |t|) ^ 2 - (1 + |(0 : ℝ)|) ^ 2))
      (𝓝[>] 0) (𝓝 2) := by
    refine hright_val.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : 0 < t := ht
    rw [abs_of_pos hpos, abs_zero, add_zero, smul_eq_mul]
    field_simp [ne_of_gt hpos]
    ring
  have hleft_eq : Tendsto (fun t : ℝ => t⁻¹ • ((1 + |t|) ^ 2 - (1 + |(0 : ℝ)|) ^ 2))
      (𝓝[<] 0) (𝓝 (-2)) := by
    refine hleft_val.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hneg : t < 0 := ht
    rw [abs_of_neg hneg, abs_zero, add_zero, smul_eq_mul]
    field_simp [ne_of_lt hneg]
    ring
  have hL2 : L = 2 := tendsto_nhds_unique hright hright_eq
  have hLm2 : L = -2 := tendsto_nhds_unique hleft hleft_eq
  linarith

private theorem main_proof :
    ∃ σ : ℝ → ℝ, LipschitzWith 1 σ ∧ (∀ x, 1 ≤ σ x) ∧
      ¬ ∃ m p : ℝ → ℝ, ContDiff ℝ ⊤ m ∧ ContDiff ℝ ⊤ p ∧
        ∀ x, m x * p x * σ x ^ 2 = 2 := by
  refine ⟨fun x => 1 + |x|, lipschitzWith_one_add_abs, fun x => by linarith [abs_nonneg x], ?_⟩
  rintro ⟨m, p, hm, hp, hid⟩
  have hmp_ne : ∀ x, m x * p x ≠ 0 := by
    intro x h0
    have := hid x
    rw [h0, zero_mul] at this
    norm_num at this
  have hfun_eq : (fun x : ℝ => (1 + |x|) ^ 2) = fun x => 2 / (m x * p x) := by
    ext x
    have h := hid x
    have hne := hmp_ne x
    exact (eq_div_iff hne).mpr (by linarith)
  have hdiff : DifferentiableAt ℝ (fun x : ℝ => 2 / (m x * p x)) 0 :=
    (differentiableAt_const (2 : ℝ)).div
      ((hm.differentiable (by simp) 0).mul (hp.differentiable (by simp) 0)) (hmp_ne 0)
  rw [← hfun_eq] at hdiff
  exact not_differentiableAt_sq_one_add_abs hdiff

end OMA.S_mo_471803_Proof

theorem OMA.solution : type_of% @OMA.S_mo_471803.main :=
  OMA.S_mo_471803_Proof.main_proof
