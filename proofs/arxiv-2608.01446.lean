import OMAStatements.S_arxiv_2608_01446

open Metric Set Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_01446.main := by
  intro G N _ _ π hπ K hK
  choose U hU emb using isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp hπ.isLocalHomeomorph
  have cover : K ⊆ ⋃ x : G, interior (U x) :=
    fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hU x)⟩
  obtain ⟨δ, hδ, hballs⟩ := lebesgue_number_lemma_of_metric hK (fun _ => isOpen_interior) cover
  refine ⟨δ, hδ, ?_⟩
  intro g hg r hr
  obtain ⟨x, hx⟩ := hballs g hg
  have sub : ball g r ⊆ U x := (ball_subset_ball hr.le).trans (hx.trans interior_subset)
  exact (emb x).isEmbedding.comp (.inclusion sub)
