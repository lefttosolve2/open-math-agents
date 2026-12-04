import OMAStatements.S_arxiv_2604_27615
import Mathlib

open Set Metric

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_27615.main := by
  intro Y _ J A B flow hflow hJ hA hB h
  set U : Set (ℝ × Y) := flow ⁻¹' Bᶜ with hU
  have hUo : IsOpen U := hB.isClosed.isOpen_compl.preimage hflow
  have hKU : J ×ˢ A ⊆ U := by
    rintro ⟨t, a⟩ ⟨ht, ha⟩ hfB
    exact (Set.disjoint_left.mp (h t ht)) ⟨a, ha, rfl⟩ hfB
  obtain ⟨δ, hδ, hsub⟩ := (hJ.prod hA).exists_thickening_subset_open hUo hKU
  refine ⟨δ, hδ, fun A' _ hH t ht => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ hyB
  obtain ⟨a, ha, hya⟩ := EMetric.exists_edist_lt_of_hausdorffEdist_lt hy hH
  have hd : dist y a < δ := by
    rw [edist_dist] at hya
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hya
  have hmem : (t, y) ∈ thickening δ (J ×ˢ A) := by
    rw [mem_thickening_iff]
    refine ⟨(t, a), ⟨ht, ha⟩, ?_⟩
    rw [Prod.dist_eq, dist_self]
    simpa [max_eq_right dist_nonneg] using hd
  exact hsub hmem hyB
