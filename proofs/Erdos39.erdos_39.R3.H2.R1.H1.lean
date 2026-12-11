import OMAReductions.R_Erdos39_erdos_39_R3_H2_R1

-- Step Erdos39.erdos_39.R3.H2.R1.H1
-- Credit: @shingokmg
-- Method: Cantor space ℕ → Bool is compact, so the sequence f has a cluster point a; the cylinder
-- fixing the first `width` coordinates of a is an open neighbourhood, hence f m lies in it for
-- arbitrarily large m.

open Filter Topology in
theorem OMA.solution : OMA.R_Erdos39_erdos_39_R3_H2_R1.H1 := by
  intro f
  obtain ⟨a, -, ha⟩ := (isCompact_univ : IsCompact (Set.univ : Set (ℕ → Bool))).exists_mapClusterPt
    (f := (atTop : Filter ℕ)) (u := f) (by simp)
  refine ⟨a, fun width cutoff => ?_⟩
  have hU : Set.pi (Set.Iio width) (fun j => ({a j} : Set Bool)) ∈ 𝓝 a := by
    apply IsOpen.mem_nhds
    · exact isOpen_set_pi (Set.finite_Iio width) (fun j _ => isOpen_discrete _)
    · simp [Set.mem_pi]
  have hfreq := (mapClusterPt_iff_frequently.mp ha) _ hU
  obtain ⟨m, hm, hmem⟩ := Filter.frequently_atTop.mp hfreq cutoff
  refine ⟨m, hm, fun j hj => ?_⟩
  have := hmem j hj
  simpa using this
