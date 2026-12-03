import OMAStatements.S_arxiv_2309_16872

open OMA.S_arxiv_2309_16872

private lemma mem_projected_face {n : ℕ} {K : Set (Space n)}
    {W : Submodule ℝ (Space n)} {u x : Space n} (hu : u ∈ W) (hx : x ∈ K) :
    W.starProjection x ∈ exposedFace (W.starProjection '' K) u ↔ x ∈ exposedFace K u := by
  have pairing (y : Space n) : inner ℝ (W.starProjection y) u = inner ℝ y u := by
    rw [W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr hu]
  constructor
  · intro hx'
    refine ⟨hx, fun y hy => ?_⟩
    simpa only [pairing] using hx'.2 (W.starProjection y) (Set.mem_image_of_mem _ hy)
  · intro hx'
    refine ⟨Set.mem_image_of_mem _ hx, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    simpa only [pairing] using hx'.2 y hy

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16872.main := by
  intro n K _ _ _ W u hu _
  ext v
  change (v ∈ W ∧ exposedFace (W.starProjection '' K) u ⊆
    exposedFace (W.starProjection '' K) v) ↔ (v ∈ W ∧ exposedFace K u ⊆ exposedFace K v)
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun x hx => ?_⟩
    exact (mem_projected_face hv hx.1).mp (h ((mem_projected_face hu hx.1).mpr hx))
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hy.1
    exact (mem_projected_face hv hx).mpr (h ((mem_projected_face hu hx).mp hy))
