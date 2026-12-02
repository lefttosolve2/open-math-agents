import OMAStatements.S_mo_288993

open OMA.S_mo_288993

theorem OMA.solution : type_of% @OMA.S_mo_288993.main := by
  intro V _ _ G _ s t
  simp only [enumerate, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨s', ⟨hs,hc⟩, t', ⟨ht,htn,htc⟩, rfl, rfl⟩
    have h (w : V) (hw : w ∈ t') (v : V) (hv : v ∈ s') : v ≠ w ∧ ¬ G.Adj v w :=
      (Finset.mem_filter.mp (ht hw)).2 v hv
    exact ⟨hs, htn, hc, htc, Finset.disjoint_left.mpr fun v hv hw => (h v hw v hv).1 rfl,
      fun v hv w hw => (h w hw v hv).2⟩
  · rintro ⟨hs,ht,hcs,hct,hd,hG⟩
    refine ⟨s, ⟨hs,hcs⟩, t, ⟨?_,ht,hct⟩, rfl, rfl⟩
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ⟨?_, hG v hv w hw⟩⟩
    rintro rfl
    exact Finset.disjoint_left.mp hd hv hw
