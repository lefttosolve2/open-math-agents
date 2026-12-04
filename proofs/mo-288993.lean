import OMAStatements.S_mo_288993

namespace OMA.P_mo_288993

open OMA.S_mo_288993

theorem solution : type_of% @OMA.S_mo_288993.main := by
  intro V _ _ G _ s t
  unfold enumerate
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨s', ⟨hs'_ne, hs'_cl⟩, t', ⟨ht'_sub, ht'_ne, ht'_cl⟩, rfl, rfl⟩
    refine ⟨hs'_ne, ht'_ne, hs'_cl, ht'_cl, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hvs hvt
      have hmem := (Finset.mem_filter.mp (ht'_sub hvt)).2 v hvs
      exact hmem.1 rfl
    · intro v hvs w hwt
      exact ((Finset.mem_filter.mp (ht'_sub hwt)).2 v hvs).2
  · rintro ⟨hs_ne, ht_ne, hs_cl, ht_cl, hdisj, hno_adj⟩
    refine ⟨s, ⟨hs_ne, hs_cl⟩, t, ⟨?_, ht_ne, ht_cl⟩, rfl, rfl⟩
    intro w hwt
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun v hvs => ?_⟩
    refine ⟨fun hEq => ?_, hno_adj v hvs w hwt⟩
    subst hEq
    exact Finset.disjoint_left.mp hdisj hvs hwt

end OMA.P_mo_288993

theorem OMA.solution : type_of% @OMA.S_mo_288993.main :=
  OMA.P_mo_288993.solution
