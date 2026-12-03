import OMAStatements.S_arxiv_1907_09547

open scoped InnerProductSpace
open OMA.S_arxiv_1907_09547

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09547.main := by
  intro n f X U η μ γ m hXU _ _ _ hη hμ hγ hγ2 hm S hSne hScl hsharp x hxX hxS hdist_le
  refine Metric.le_infEDist.2 ?_
  rintro v ⟨a, ha, b, hb, rfl⟩
  obtain ⟨z, hzS, hz_dist⟩ := hScl.exists_infDist_eq_dist hSne x
  have hzX : z ∈ X := hzS.1
  have hfz : f z = m := hzS.2
  have hzU : z ∈ U := hXU hzX
  set d : ℝ := Metric.infDist x S
  have hd_eq : ‖z - x‖ = d := by
    rw [hz_dist, dist_comm, dist_eq_norm]
  have hd_pos : 0 < d := by
    have hne : x ≠ z := fun h => hxS (h ▸ hzS)
    rw [hz_dist]
    exact dist_pos.2 hne
  have hsubg : f x + ⟪a, z - x⟫_ℝ ≤ m + η / 2 * d ^ 2 := by
    have h1 := ha z hzU
    rwa [hfz, hd_eq] at h1
  have hnormc : ⟪b, z - x⟫_ℝ ≤ 0 := hb z hzX
  have hsh : μ * d ≤ f x - m := hsharp x hxX
  have hcomb : μ * d - η / 2 * d ^ 2 ≤ ⟪a + b, x - z⟫_ℝ := by
    have hinner : ⟪a + b, x - z⟫_ℝ = -(⟪a, z - x⟫_ℝ + ⟪b, z - x⟫_ℝ) := by
      have hneg : x - z = -(z - x) := by abel
      rw [hneg, inner_neg_right, inner_add_left]
    linarith
  have hcs : ⟪a + b, x - z⟫_ℝ ≤ ‖a + b‖ * d := by
    have h1 := real_inner_le_norm (a + b) (x - z)
    have h2 : ‖x - z‖ = d := by rw [norm_sub_rev, hd_eq]
    rwa [h2] at h1
  have hdiv : μ - η / 2 * d ≤ ‖a + b‖ := by
    have hmul : (μ - η / 2 * d) * d ≤ ‖a + b‖ * d := by nlinarith
    exact le_of_mul_le_mul_right hmul hd_pos
  have hηd : η / 2 * d ≤ γ / 2 * μ := by
    have h1 : η * d ≤ γ * μ := by
      have := mul_le_mul_of_nonneg_left hdist_le (le_of_lt hη)
      rwa [mul_div_cancel₀ _ (ne_of_gt hη)] at this
    linarith
  have hnorm_ge : (1 - γ / 2) * μ ≤ ‖a + b‖ := by linarith
  rw [edist_dist, dist_zero_left]
  exact ENNReal.ofReal_le_ofReal hnorm_ge
