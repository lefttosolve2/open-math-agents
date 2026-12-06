import OMAStatements.S_arxiv_2412_17385

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17385.main := by
  intro L _ _ K _ x y a b h_imm hx hy hle
  have hK_ne : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  have hK_closed : IsClosed (K : Set L) := IsComplete.isClosed (completeSpace_coe_iff_isComplete.mp inferInstance)
  have hx_pos : 0 < Metric.infDist x (K : Set L) := by
    have hx' : x ∉ closure (K : Set L) := by rwa [hK_closed.closure_eq]
    exact (Metric.infDist_pos_iff_notMem_closure hK_ne).mp hx'
  have hy_lt : ∀ k : K, Metric.infDist y (K : Set L) < dist y (k : L) := by
    intro k
    have hne : y - (k : L) ≠ 0 := sub_ne_zero.mpr fun h => hy (h ▸ k.2)
    obtain ⟨k', hk'⟩ := h_imm (y - (k : L)) hne
    have hmem : ((k + k' : K) : L) ∈ (K : Set L) := (k + k').2
    calc Metric.infDist y (K : Set L)
        ≤ dist y ((k + k' : K) : L) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖y - (k : L) - (k' : L)‖ := by
          rw [dist_eq_norm]
          push_cast
          ring_nf
      _ < ‖y - (k : L)‖ := hk'
      _ = dist y (k : L) := (dist_eq_norm y (k : L)).symm
  let z : L := (a : L) * x + (b : L)
  have ha : a ≠ 0 := by
    intro ha0
    have hz_eq : z = (b : L) := by simp [z, ha0]
    have h1 : dist y (b : L) ≤ Metric.infDist y (K : Set L) := hz_eq ▸ hle
    exact (hy_lt b).not_ge h1
  have hz_eq_inf : Metric.infDist z (K : Set L) = Metric.infDist y (K : Set L) := by
    have hdist_eq : ∀ k : K, dist z (k : L) = dist y (k : L) := by
      intro k
      have hlt : dist y z < dist y (k : L) := lt_of_le_of_lt hle (hy_lt k)
      have h1 : dist z (k : L) ≤ dist y (k : L) := by
        calc dist z (k : L) ≤ max (dist z y) (dist y (k : L)) := IsUltrametricDist.dist_triangle_max z y (k : L)
          _ = dist y (k : L) := max_eq_right (by rw [dist_comm]; exact hlt.le)
      have h2 : dist y (k : L) ≤ dist z (k : L) := by
        have htri := IsUltrametricDist.dist_triangle_max y z (k : L)
        rcases le_max_iff.mp htri with h | h
        · exact absurd h hlt.not_ge
        · exact h
      exact le_antisymm h1 h2
    apply le_antisymm
    · refine Metric.le_infDist hK_ne |>.mpr fun k hk => ?_
      rw [← hdist_eq ⟨k, hk⟩]
      exact Metric.infDist_le_dist_of_mem hk
    · refine Metric.le_infDist hK_ne |>.mpr fun k hk => ?_
      rw [hdist_eq ⟨k, hk⟩]
      exact Metric.infDist_le_dist_of_mem hk
  have ha_pos : 0 < ‖(a : L)‖ := norm_pos_iff.mpr (by exact_mod_cast ha)
  have hz_scale : Metric.infDist z (K : Set L) = ‖(a : L)‖ * Metric.infDist x (K : Set L) := by
    apply le_antisymm
    · rw [← div_le_iff₀' ha_pos]
      refine (Metric.le_infDist hK_ne).mpr fun k hk => ?_
      rw [div_le_iff₀' ha_pos]
      have hmem : (a : L) * k + (b : L) ∈ (K : Set L) := K.add_mem (K.mul_mem a.2 hk) b.2
      calc Metric.infDist z (K : Set L)
          ≤ dist z ((a : L) * k + (b : L)) := Metric.infDist_le_dist_of_mem hmem
        _ = ‖(a : L) * (x - k)‖ := by simp only [z, dist_eq_norm]; ring_nf
        _ = ‖(a : L)‖ * dist x k := by rw [norm_mul, dist_eq_norm]
    · refine (Metric.le_infDist hK_ne).mpr fun k hk => ?_
      have hmem : (a : L)⁻¹ * (k - (b : L)) ∈ (K : Set L) :=
        K.mul_mem (K.inv_mem a.2) (K.sub_mem hk b.2)
      calc ‖(a : L)‖ * Metric.infDist x (K : Set L)
          ≤ ‖(a : L)‖ * dist x ((a : L)⁻¹ * (k - (b : L))) :=
            mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hmem) (norm_nonneg _)
        _ = ‖(a : L) * (x - (a : L)⁻¹ * (k - (b : L)))‖ := by rw [norm_mul, dist_eq_norm]
        _ = dist z k := by
            have haL : (a : L) ≠ 0 := by exact_mod_cast ha
            simp only [z, dist_eq_norm, mul_sub, ← mul_assoc, mul_inv_cancel₀ haL, one_mul]
            ring_nf
  have hmul : ‖(a : L)‖ * Metric.infDist x (K : Set L) = Metric.infDist y (K : Set L) :=
    hz_scale.symm.trans hz_eq_inf
  exact (eq_div_of_mul_eq hx_pos.ne' hmul)
