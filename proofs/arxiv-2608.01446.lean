import OMAStatements.S_arxiv_2608_01446
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_01446.main := by
  intro G N _ _ π hπ K hK
  have hloc := hπ.isLocalHomeomorph
  choose e he using hloc
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric (c := fun g => (e g).source) hK
    (fun g => (e g).open_source) (fun g _ => Set.mem_iUnion.2 ⟨g, (he g).1⟩)
  refine ⟨δ, hδ, fun g hg r hr => ?_⟩
  obtain ⟨i, hi⟩ := hcov g hg
  have hsub : Metric.ball g r ⊆ (e i).source := (Metric.ball_subset_ball hr.le).trans hi
  have h1 : Topology.IsEmbedding ((e i).source.domRestrict (e i)) :=
    (e i).isOpenEmbedding_restrict.isEmbedding
  have h2 := h1.comp (Topology.IsEmbedding.inclusion hsub)
  have heq : (Metric.ball g r).domRestrict π =
      (e i).source.domRestrict (e i) ∘ Set.inclusion hsub := by
    funext x
    simp only [Function.comp, Set.domRestrict, Set.inclusion]
    rw [(he i).2]
  rw [heq]
  exact h2
