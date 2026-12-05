import OMAStatements.S_arxiv_2604_27615
import Mathlib

open Set Metric in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_27615.main := by
  intro Y _ J A B flow hflow hJ hA hB h
  have hU : IsOpen (flow ⁻¹' Bᶜ) := hB.isClosed.isOpen_compl.preimage hflow
  have hsub : J ×ˢ A ⊆ flow ⁻¹' Bᶜ := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩ hB'
    exact (Set.disjoint_left.mp (h t ht)) ⟨y, hy, rfl⟩ hB'
  obtain ⟨δ, hδ, hthick⟩ := (hJ.prod hA).exists_thickening_subset_open hU hsub
  refine ⟨δ, hδ, fun A' _ hA' t ht => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ hyB
  obtain ⟨z, hz, hyz⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hy hA'
  have hd : dist y z < δ := by
    rw [edist_dist] at hyz
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hyz
  have hmem : (t, y) ∈ thickening δ (J ×ˢ A) := by
    rw [mem_thickening_iff]
    refine ⟨(t, z), ⟨ht, hz⟩, ?_⟩
    rw [Prod.dist_eq]
    exact max_lt (by simpa using hδ) hd
  exact hthick hmem hyB
