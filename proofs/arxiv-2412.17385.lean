import OMAStatements.S_arxiv_2412_17385

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17385.main := by
  intro L _ _ K _ x y a b himm hx hy hdist
  have hK_closed : IsClosed (K : Set L) :=
    (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace K›).isClosed
  have hK_ne : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  have hx_pos : 0 < Metric.infDist x K := by
    have hne : Metric.infDist x K ≠ 0 := by
      intro h0
      exact hx ((hK_closed.mem_iff_infDist_zero hK_ne).mpr h0)
    exact lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne)
  have hstrict : ∀ c : K, Metric.infDist y K < dist y (c : L) := fun c => by
    have hw_ne : y - (c : L) ≠ 0 := fun h0 => hy (sub_eq_zero.mp h0 ▸ c.2)
    obtain ⟨k, hk⟩ := himm (y - (c : L)) hw_ne
    have hmem : (c : L) + (k : L) ∈ (K : Set L) := K.add_mem c.2 k.2
    calc Metric.infDist y K ≤ dist y ((c : L) + (k : L)) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖(y - (c : L)) - (k : L)‖ := by rw [dist_eq_norm, sub_add_eq_sub_sub]
      _ < ‖y - (c : L)‖ := hk
      _ = dist y (c : L) := (dist_eq_norm _ _).symm
  have ha_ne : (a : L) ≠ 0 := by
    intro ha0
    have hb_le : dist y (b : L) ≤ Metric.infDist y K := by
      simpa [ha0] using hdist
    exact not_lt.mpr hb_le (hstrict b)
  have ha_norm_pos : 0 < ‖(a : L)‖ := norm_pos_iff.mpr ha_ne
  have hdist_eq : ∀ k : K, dist y ((a : L) * (k : L) + (b : L)) = ‖(a : L)‖ * dist x (k : L) := by
    intro k
    let c : K := a * k + b
    have hlt : dist y ((a : L) * x + (b : L)) < dist y (c : L) :=
      lt_of_le_of_lt hdist (hstrict c)
    have htri1 : dist y (c : L) ≤
        max (dist y ((a : L) * x + (b : L))) (dist ((a : L) * x + (b : L)) (c : L)) :=
      IsUltrametricDist.dist_triangle_max y ((a : L) * x + (b : L)) (c : L)
    have htri2 : dist ((a : L) * x + (b : L)) (c : L) ≤
        max (dist ((a : L) * x + (b : L)) y) (dist y (c : L)) :=
      IsUltrametricDist.dist_triangle_max ((a : L) * x + (b : L)) y (c : L)
    rw [dist_comm ((a : L) * x + (b : L)) y] at htri2
    have h1 : dist y (c : L) ≤ dist ((a : L) * x + (b : L)) (c : L) := by
      rcases max_le_iff.mp (le_refl (max (dist y ((a : L) * x + (b : L)))
          (dist ((a : L) * x + (b : L)) (c : L)))) with ⟨_, _⟩
      rcases le_max_iff.mp htri1 with hbad | hgood
      · exact absurd hbad (not_le.mpr hlt)
      · exact hgood
    have h2 : dist ((a : L) * x + (b : L)) (c : L) ≤ dist y (c : L) :=
      le_trans htri2 (max_le (le_of_lt hlt) le_rfl)
    have heq : dist y (c : L) = dist ((a : L) * x + (b : L)) (c : L) := le_antisymm h1 h2
    have hcalc : dist ((a : L) * x + (b : L)) (c : L) = ‖(a : L)‖ * dist x (k : L) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : (a : L) * x + (b : L) - (c : L) = (a : L) * (x - (k : L)) := by
        simp only [c, Subfield.coe_add, Subfield.coe_mul]
        ring
      rw [hsub, norm_mul]
    simpa [c, Subfield.coe_add, Subfield.coe_mul] using heq.trans hcalc
  have hmul : Metric.infDist y K = ‖(a : L)‖ * Metric.infDist x K := by
    apply le_antisymm
    · have hdiv : Metric.infDist y K / ‖(a : L)‖ ≤ Metric.infDist x K := by
        refine (Metric.le_infDist hK_ne).mpr fun k hk => ?_
        rw [div_le_iff₀ ha_norm_pos, mul_comm]
        rw [← hdist_eq ⟨k, hk⟩]
        exact Metric.infDist_le_dist_of_mem (K.add_mem (K.mul_mem a.2 hk) b.2)
      rwa [div_le_iff₀ ha_norm_pos, mul_comm] at hdiv
    · refine (Metric.le_infDist hK_ne).mpr fun c hc => ?_
      have ha_ne' : a ≠ 0 := fun h0 => ha_ne (by simp [h0])
      let k : K := a⁻¹ * (⟨c, hc⟩ - b)
      have hck : (a : L) * (k : L) + (b : L) = c := by
        simp only [k, Subfield.coe_mul, Subfield.coe_inv, Subfield.coe_sub]
        rw [← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul, sub_add_cancel]
      rw [← hck, hdist_eq k]
      exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem k.2) (norm_nonneg _)
  rw [hmul, mul_div_cancel_right₀ _ (ne_of_gt hx_pos)]
