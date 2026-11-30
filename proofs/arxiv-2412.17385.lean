import OMAStatements.S_arxiv_2412_17385

open Metric

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17385.main := by
  intro L _ _ K _ x y a b himm hx hy hball
  have hK : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  have hstrict (k : L) (hk : k ∈ K) : infDist y K < dist y k := by
    obtain ⟨c, hc⟩ := himm (y - k) (sub_ne_zero.mpr (fun h => hy (by rwa [h])))
    have hd : dist y (k + (c : L)) < dist y k := by
      rw [dist_eq_norm, dist_eq_norm, ← sub_sub]
      exact hc
    exact (infDist_le_dist_of_mem (K.add_mem hk c.property)).trans_lt hd
  have ha : (a : L) ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_add] at hball
    exact (hstrict b b.property).not_ge hball
  let z : L := (a : L) * x + b
  have hzdist (k : L) (hk : k ∈ K) : dist z k = dist y k := by
    have hlt : dist y z < dist y k := hball.trans_lt (hstrict k hk)
    rw [dist_comm z k, IsUltrametricDist.dist_eq_max_of_dist_ne_dist k y z
      (show dist k y ≠ dist y z by rw [dist_comm k y]; exact hlt.ne'),
      max_eq_left (show dist y z ≤ dist k y by rw [dist_comm k y]; exact hlt.le), dist_comm k y]
  have hyz : infDist y K = infDist z K := by
    apply le_antisymm
    · apply (le_infDist hK).2
      intro k hk
      rw [hzdist k hk]
      exact infDist_le_dist_of_mem hk
    · apply (le_infDist hK).2
      intro k hk
      rw [← hzdist k hk]
      exact infDist_le_dist_of_mem hk
  have hscale (k : L) : dist z ((a : L) * k + b) = ‖(a : L)‖ * dist x k := by
    simp only [z, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul]
  have hm : 0 < ‖(a : L)‖ := norm_pos_iff.mpr ha
  have hz : infDist z K = ‖(a : L)‖ * infDist x K := by
    apply le_antisymm
    · rw [mul_comm]
      apply (div_le_iff₀ hm).mp
      apply (le_infDist hK).2
      intro k hk
      apply (div_le_iff₀ hm).2
      rw [mul_comm, ← hscale]
      exact infDist_le_dist_of_mem (K.add_mem (K.mul_mem a.property hk) b.property)
    · apply (le_infDist hK).2
      intro k hk
      let r : L := (k - (b : L)) / (a : L)
      have hr : r ∈ K := K.div_mem (K.sub_mem hk b.property) a.property
      have hkr : (a : L) * r + b = k := by
        dsimp [r]
        field_simp
        ring
      rw [← hkr, hscale]
      exact mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hr) hm.le
  have hclosed : IsClosed (K : Set L) := by
    have hi : Isometry (Subtype.val : K → L) := isometry_subtype_coe
    have hrange : Set.range (Subtype.val : K → L) = (K : Set L) :=
      @Subtype.range_val L (K : Set L)
    rw [← hrange]
    exact hi.isClosedEmbedding.isClosed_range
  have hxpos := (hclosed.notMem_iff_infDist_pos hK).mp hx
  apply (eq_div_iff hxpos.ne').2
  rw [hyz, hz]
