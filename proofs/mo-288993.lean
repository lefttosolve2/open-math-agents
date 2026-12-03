import OMAStatements.S_mo_288993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_288993.main := by
  intro V _ _ G _ s t
  unfold OMA.S_mo_288993.enumerate
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
    Finset.mem_univ, true_and, Prod.mk.injEq, Finset.subset_univ]
  constructor
  · rintro ⟨s', ⟨hs1, hs2⟩, t', ⟨ht0, ht1, ht2⟩, rfl, rfl⟩
    refine ⟨hs1, ht1, hs2, ht2, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv hvt
      exact ((Finset.mem_filter.mp (ht0 hvt)).2 v hv).1 rfl
    · intro v hv w hw
      exact ((Finset.mem_filter.mp (ht0 hw)).2 v hv).2
  · rintro ⟨hs, ht, hcs, hct, hdisj, hadj⟩
    refine ⟨s, ⟨hs, hcs⟩, t, ⟨?_, ht, hct⟩, rfl, rfl⟩
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ⟨?_, hadj v hv w hw⟩⟩
    rintro rfl
    exact Finset.disjoint_left.mp hdisj hv hw
