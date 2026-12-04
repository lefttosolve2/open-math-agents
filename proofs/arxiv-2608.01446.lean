import OMAStatements.S_arxiv_2608_01446
import Mathlib

/-!
A covering map is a local homeomorphism, so every point x has a neighbourhood U x on which the
restriction of π is an (open) embedding. The interiors of these sets form an open cover of the
compact set K; a Lebesgue number δ of this cover works as r₀: a ball of radius r < δ around a
point of K lies in some U x, and the restriction of π to it is the restriction to U x composed
with the inclusion, an embedding.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_01446.main := by
  intro G N _ _ π hπ K hK
  have hloc := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1 hπ.isLocalHomeomorph
  choose U hU hemb using hloc
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric hK (c := fun x => interior (U x))
    (fun _ => isOpen_interior)
    (fun x _ => Set.mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hU x)⟩)
  refine ⟨δ, hδ, fun g hg r hr => ?_⟩
  obtain ⟨i, hi⟩ := hcov g hg
  have hsub : Metric.ball g r ⊆ U i :=
    ((Metric.ball_subset_ball hr.le).trans hi).trans interior_subset
  exact (hemb i).toIsEmbedding.comp (Topology.IsEmbedding.inclusion hsub)
