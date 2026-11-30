import OMAStatements.S_mo_288993

open OMA.S_mo_288993

theorem OMA.solution : type_of% @OMA.S_mo_288993.main := by
  intro V _ _ G _ s t
  simp only [enumerate, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨s', ⟨hs, hsc⟩, t', ⟨htsub, ht, htc⟩, rfl, rfl⟩
    refine ⟨hs, ht, hsc, htc, Finset.disjoint_left.mpr ?_, ?_⟩
    · intro v hv₁ hv₂
      exact ((Finset.mem_filter.mp (htsub hv₂)).2 v hv₁).1 rfl
    · intro v hv w hw
      exact ((Finset.mem_filter.mp (htsub hw)).2 v hv).2
  · rintro ⟨hs, ht, hsc, htc, hd, ha⟩
    refine ⟨s, ⟨hs, hsc⟩, t, ⟨?_, ht, htc⟩, rfl, rfl⟩
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ⟨?_, ha v hv w hw⟩⟩
    rintro rfl
    exact Finset.disjoint_left.mp hd hv hw
