import OMAStatements.S_mo_304470

open OMA.S_mo_304470 Set TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_304470.main := by
  intro X _ hInf hincomp hT
  letI : Infinite X := hInf
  letI : TopologicalSpace X := orderTop X
  letI : T2Space X := hT
  have hle (x y : X) : x ≤ y ↔ x = y := by grind
  have hc : (TopologicalSpace.cofinite : TopologicalSpace X) ≤ orderTop X := by
    apply le_generateFrom
    rintro s (⟨x, rfl⟩ | ⟨x, rfl⟩) _
    · simpa only [hle, compl_setOf, not_not, setOf_eq_eq_singleton'] using finite_singleton x
    · simp_all
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hxy
  have hu' : uᶜ.Finite := hc u hu ⟨x, hxu⟩
  have hv' : vᶜ.Finite := hc v hv ⟨y, hyv⟩
  have hall : uᶜ ∪ vᶜ = (univ : Set X) := by grind
  exact infinite_univ (hall ▸ hu'.union hv')
