import OMAStatements.S_mo_358403

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_358403.main := by
  intro E F G _ _ _ _ i hi hI f hf hK
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨K, hc, hnear⟩ := hK x
  have hx : f x ∈ K := mem_of_mem_nhds (s := f ⁻¹' K) hnear
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have he : IsEmbedding (fun z : K => i z) :=
    ((hi.comp continuous_subtype_val).isClosedEmbedding
      (hI.comp Subtype.val_injective)).isEmbedding
  rw [ContinuousAt, tendsto_def]
  intro U hU
  have hs : (fun z : K => z.val) ⁻¹' U ∈ 𝓝 (⟨f x, hx⟩ : K) :=
    continuous_subtype_val.continuousAt hU
  rw [he.isInducing.nhds_eq_comap] at hs
  obtain ⟨V, hV, hVU⟩ := mem_comap.mp hs
  filter_upwards [hf.continuousAt hV, hnear] with y hy hyK
  exact hVU (a := ⟨f y, hyK⟩) hy
