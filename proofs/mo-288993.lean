import OMAStatements.S_mo_288993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_288993.main := by
  intro V _ _ G _ s t
  simp only [OMA.S_mo_288993.enumerate, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    Finset.mem_image, Prod.mk.injEq, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨s', ⟨hs1, hs2⟩, t', ⟨ht0, ht1, ht2⟩, rfl, rfl⟩
    refine ⟨hs1, ht1, hs2, ht2, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv hvt
      have h3 := ht0 hvt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact (h3 v hv).1 rfl
    · intro v hv w hw
      have h3 := ht0 hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact (h3 v hv).2
  · rintro ⟨hs1, ht1, hs2, ht2, hd, hna⟩
    refine ⟨s, ⟨hs1, hs2⟩, t, ⟨?_, ht1, ht2⟩, rfl, rfl⟩
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro v hv
    exact ⟨fun h => Finset.disjoint_left.mp hd hv (h ▸ hw), hna v hv w hw⟩
