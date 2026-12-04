import OMAStatements.S_arxiv_2309_16872

open Set OMA.S_arxiv_2309_16872

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16872.main := by
  intro n K _ _ _ W u hu _
  let P := W.starProjection '' K
  have hproj {v : Space n} (hv : v ∈ W) (x : Space n) :
      inner ℝ (W.starProjection x) v = inner ℝ x v := by
    have h := W.starProjection_inner_eq_zero x v hv
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.symm
  have hface {v : Space n} (hv : v ∈ W) {x : Space n} (hx : x ∈ K) :
      W.starProjection x ∈ exposedFace P v ↔ x ∈ exposedFace K v := by
    constructor
    · rintro ⟨_,hf⟩
      refine ⟨hx,fun y hy => ?_⟩
      simpa only [hproj hv] using hf _ (mem_image_of_mem _ hy)
    · rintro ⟨_,hf⟩
      refine ⟨mem_image_of_mem _ hx,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      simpa only [hproj hv] using hf y hy
  ext v
  change (v ∈ W ∧ exposedFace P u ⊆ exposedFace P v) ↔
    (v ∈ W ∧ exposedFace K u ⊆ exposedFace K v)
  refine and_congr_right fun hv => ⟨?_,?_⟩
  · intro hp x hx
    exact (hface hv hx.1).mp (hp ((hface hu hx.1).mpr hx))
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := hx.1
    exact (hface hv hy).mpr (h ((hface hu hy).mp hx))
