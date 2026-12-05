import OMAStatements.S_arxiv_1907_09547

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09547.main := by
  intro n f X U η μ γ m hXU _ _ _ hη hμ _ hγ _ S hne hclosed hsharp x hx hnot htube
  obtain ⟨z, hz, hdist⟩ := hclosed.exists_infDist_eq_dist hne x
  have hnorm : ‖z - x‖ = Metric.infDist x S := by
    rw [← dist_eq_norm, dist_comm, ← hdist]
  have hpos : 0 < Metric.infDist x S := (hclosed.notMem_iff_infDist_pos hne).mp hnot
  have hbound : η * Metric.infDist x S ≤ γ * μ := by
    simpa only [mul_comm (Metric.infDist x S) η] using (le_div_iff₀ hη).mp htube
  apply Metric.le_infEDist.mpr
  rintro v ⟨a, ha, b, hb, rfl⟩
  have hsupp := ha z (hXU hz.1)
  have hnormal := hb z hz.1
  have hsum : ⟪a + b, z - x⟫_ℝ = ⟪a, z - x⟫_ℝ + ⟪b, z - x⟫_ℝ :=
    inner_add_left _ _ _
  have hcs := real_inner_le_norm (-(a + b)) (z - x)
  rw [inner_neg_left, norm_neg, hnorm, hsum] at hcs
  rw [hz.2, hnorm] at hsupp
  have hgradient : (μ - η / 2 * Metric.infDist x S) * Metric.infDist x S ≤
      ‖a + b‖ * Metric.infDist x S := by
    nlinarith only [hsharp x hx, hsupp, hnormal, hcs]
  have hlower := le_of_mul_le_mul_right hgradient hpos
  rw [edist_dist, dist_zero_left]
  apply ENNReal.ofReal_le_ofReal
  linarith
