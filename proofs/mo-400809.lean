import OMAStatements.S_mo_400809

open Set

theorem OMA.solution : type_of% @OMA.S_mo_400809.main := by
  intro t h0 h1
  refine ⟨t, 0, 1 - t, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have hcl : (t, (0 : ℝ)) ∈ closure (OMA.S_mo_400809.A \ OMA.S_mo_400809.B t) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (ε / 2) ((1 - t) / 2)
      have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
      refine ⟨(t + δ, 0), ?_, ?_⟩
      · refine ⟨⟨⟨by linarith, by linarith [min_le_right (ε / 2) ((1 - t) / 2)]⟩,
          ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
        intro hb
        have ht : t + δ ≤ t := hb.1.2
        linarith
      · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [sub_self, abs_zero]
        have h1' : |t - (t + δ)| = δ := by
          rw [show t - (t + δ) = -δ by ring, abs_neg, abs_of_pos hδpos]
        rw [h1', max_eq_left hδpos.le]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hni : (t, (0 : ℝ)) ∉ interior (OMA.S_mo_400809.A \ OMA.S_mo_400809.B t) := by
      intro hi
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hi
      obtain ⟨r, hr, hball⟩ := hi
      have hmem : (t - r / 2, (0 : ℝ)) ∈ Metric.ball (t, (0 : ℝ)) r := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [sub_self, abs_zero]
        have : |(t - r / 2) - t| = r / 2 := by
          rw [show (t - r / 2) - t = -(r / 2) by ring, abs_neg, abs_of_pos (by linarith)]
        rw [this, max_eq_left (by linarith)]
        linarith
      have hs := hball hmem
      by_cases hneg : 0 ≤ t - r / 2
      · exact hs.2 ⟨⟨hneg, by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩
      · exact hneg hs.1.1.1
    exact ⟨hcl, hni⟩
  · have hmemS : (t + (1 - t), (0 : ℝ)) ∈ OMA.S_mo_400809.A \ OMA.S_mo_400809.B t := by
      rw [show t + (1 - t) = (1 : ℝ) by ring]
      refine ⟨⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
      intro hb
      linarith [hb.1.2]
    have hni : (t + (1 - t), (0 : ℝ)) ∉ interior (OMA.S_mo_400809.A \ OMA.S_mo_400809.B t) := by
      intro hi
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hi
      obtain ⟨r, hr, hball⟩ := hi
      have hmem : (1 + r / 2, (0 : ℝ)) ∈ Metric.ball (t + (1 - t), (0 : ℝ)) r := by
        rw [show t + (1 - t) = (1 : ℝ) by ring, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [sub_self, abs_zero]
        have : |(1 + r / 2) - 1| = r / 2 := by
          rw [show (1 + r / 2) - 1 = r / 2 by ring, abs_of_pos (by linarith)]
        rw [this, max_eq_left (by linarith)]
        linarith
      have hs := hball hmem
      linarith [hs.1.1.2]
    exact ⟨subset_closure hmemS, hni⟩
  · have hcl : (t, (0 : ℝ) + (1 - t)) ∈ closure (OMA.S_mo_400809.A \ OMA.S_mo_400809.B t) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (ε / 2) ((1 - t) / 2)
      have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
      refine ⟨(t + δ, 1 - t), ?_, ?_⟩
      · refine ⟨⟨⟨by linarith, by linarith [min_le_right (ε / 2) ((1 - t) / 2)]⟩,
          ⟨by linarith, by linarith⟩⟩, ?_⟩
        intro hb
        linarith [hb.1.2]
      · rw [zero_add, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [sub_self, abs_zero]
        have h1' : |t - (t + δ)| = δ := by
          rw [show t - (t + δ) = -δ by ring, abs_neg, abs_of_pos hδpos]
        rw [h1', max_eq_left hδpos.le]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hni : (t, (0 : ℝ) + (1 - t)) ∉ interior (OMA.S_mo_400809.A \ OMA.S_mo_400809.B t) := by
      intro hi
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hi
      obtain ⟨r, hr, hball⟩ := hi
      have hmem : (t - r / 2, (1 - t)) ∈ Metric.ball (t, (0 : ℝ) + (1 - t)) r := by
        rw [zero_add, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [sub_self, abs_zero]
        have : |(t - r / 2) - t| = r / 2 := by
          rw [show (t - r / 2) - t = -(r / 2) by ring, abs_neg, abs_of_pos (by linarith)]
        rw [this, max_eq_left (by linarith)]
        linarith
      have hs := hball hmem
      by_cases hneg : 0 ≤ t - r / 2
      · exact hs.2 ⟨⟨hneg, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · exact hneg hs.1.1.1
    exact ⟨hcl, hni⟩
  · have hmemS : (t + (1 - t), (0 : ℝ) + (1 - t)) ∈ OMA.S_mo_400809.A \ OMA.S_mo_400809.B t := by
      rw [show t + (1 - t) = (1 : ℝ) by ring, zero_add]
      refine ⟨⟨⟨by linarith, le_rfl⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
      intro hb
      linarith [hb.1.2]
    have hni : (t + (1 - t), (0 : ℝ) + (1 - t)) ∉ interior (OMA.S_mo_400809.A \ OMA.S_mo_400809.B t) := by
      intro hi
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hi
      obtain ⟨r, hr, hball⟩ := hi
      have hmem : (1 + r / 2, 1 - t) ∈ Metric.ball (t + (1 - t), (0 : ℝ) + (1 - t)) r := by
        rw [show t + (1 - t) = (1 : ℝ) by ring, zero_add, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [sub_self, abs_zero]
        have : |(1 + r / 2) - 1| = r / 2 := by
          rw [show (1 + r / 2) - 1 = r / 2 by ring, abs_of_pos (by linarith)]
        rw [this, max_eq_left (by linarith)]
        linarith
      have hs := hball hmem
      linarith [hs.1.1.2]
    exact ⟨subset_closure hmemS, hni⟩
  · intro hb
    linarith [hb.1.2]
