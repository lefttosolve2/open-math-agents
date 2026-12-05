import OMAStatements.S_arxiv_2604_27615
import Mathlib

-- Problem: arxiv-2604.27615
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_27615.main := by
  intro Y _ J A B flow hflow hJ hA hB h
  have hK : IsCompact (J ×ˢ A) := hJ.prod hA
  have hFK : IsCompact (flow '' (J ×ˢ A)) := hK.image hflow
  have hdisj : Disjoint (flow '' (J ×ˢ A)) B := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ hb
    exact Set.disjoint_left.mp (h t ht) ⟨y, hy, rfl⟩ hb
  obtain ⟨ε, hε, hεd⟩ := hdisj.exists_thickenings hFK hB.isClosed
  have hr : {p : Y × Y | dist p.1 p.2 < ε} ∈ uniformity Y := Metric.dist_mem_uniformity hε
  have hU := hK.uniformContinuousAt_of_continuousAt flow (fun a _ => hflow.continuousAt) hr
  rw [Metric.mem_uniformity_dist] at hU
  obtain ⟨δ, hδ, hδU⟩ := hU
  refine ⟨δ, hδ, fun A' _ hA' t ht => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y', hy', rfl⟩ hb
  obtain ⟨y, hy, hyy⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hy' hA'
  have hd : dist y y' < δ := by
    rw [edist_comm, edist_dist] at hyy
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hyy
  have hd2 : dist ((t, y) : ℝ × Y) (t, y') < δ := by
    rw [Prod.dist_eq]
    exact max_lt (by simpa using hδ) hd
  have h3 : dist (flow (t, y)) (flow (t, y')) < ε := hδU hd2 ⟨ht, hy⟩
  have h4 : flow (t, y') ∈ Metric.thickening ε (flow '' (J ×ˢ A)) := by
    rw [Metric.mem_thickening_iff]
    exact ⟨flow (t, y), ⟨(t, y), ⟨ht, hy⟩, rfl⟩, by rw [dist_comm]; exact h3⟩
  have h5 : flow (t, y') ∈ Metric.thickening ε B := Metric.self_subset_thickening hε B hb
  exact Set.disjoint_left.mp hεd h4 h5
