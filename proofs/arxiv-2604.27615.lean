import OMAStatements.S_arxiv_2604_27615
import Mathlib

/-!
The compact set J × A lies in the open set flow⁻¹(Bᶜ), so some δ-thickening of it does too.
A point y' of A' is within distance δ of a point y of A, so (t, y') is in that thickening.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_27615.main := by
  intro Y _ J A B flow hflow hJ hA hB h
  have hU : IsOpen (flow ⁻¹' Bᶜ) := hB.isClosed.isOpen_compl.preimage hflow
  have hK : J ×ˢ A ⊆ flow ⁻¹' Bᶜ := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact Set.disjoint_left.mp (h t ht) ⟨y, hy, rfl⟩
  obtain ⟨δ, hδ, hsub⟩ := (hJ.prod hA).exists_thickening_subset_open hU hK
  refine ⟨δ, hδ, fun A' _ hA' t ht => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y', hy', rfl⟩ hB'
  have h1 : Metric.infEDist y' A < ENNReal.ofReal δ :=
    lt_of_le_of_lt (Metric.infEDist_le_hausdorffEDist_of_mem hy') hA'
  obtain ⟨y, hy, hyy⟩ := Metric.infEDist_lt_iff.mp h1
  have hd : dist y' y < δ := by
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at hyy
    exact hyy
  have hmem : (t, y') ∈ Metric.thickening δ (J ×ˢ A) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(t, y), ⟨ht, hy⟩, ?_⟩
    rw [Prod.dist_eq, dist_self]
    exact max_lt hδ hd
  exact hsub hmem hB'
