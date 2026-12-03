import OMAStatements.S_arxiv_1901_08393

open OMA.S_arxiv_1901_08393

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_08393.main := by
  intro E _ _ B l T u v c C hc _ hs hB hload hv hu hgal
  have hnv : v ≠ 0 := by
    intro h
    obtain ⟨w,hw,hn⟩ := hload
    exact hn (by rw [← hgal w hw,h,map_zero,LinearMap.zero_apply])
  have hp : 0 < l v := by
    rw [← hgal v hv]
    exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hnv))).trans_le (hB v).1
  have hcross : B u v = B v v := (hu _).trans (hgal v hv).symm
  have he : B (u-v) (u-v) = l u - l v := by
    simp only [map_sub,LinearMap.sub_apply]
    rw [hs v u,hcross,hu,hgal v hv]
    ring
  have hnon : 0 ≤ B (u-v) (u-v) :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hB (u-v)).1
  have hπ : 0 < 4 * Real.pi := by positivity
  refine ⟨div_pos hp hπ,?_,?_,(hB _).1,(hB _).2⟩
  · unfold capacity
    apply div_le_div_of_nonneg_right _ hπ.le
    linarith only [he,hnon]
  · rw [he]
    unfold capacity
    field_simp [hπ.ne']
