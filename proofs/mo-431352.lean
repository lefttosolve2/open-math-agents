import OMAStatements.S_mo_431352

open OMA.S_mo_431352

theorem OMA.solution : type_of% @OMA.S_mo_431352.main := by
  intro R G M _ _ _ _ _ _ ρ _ B hB_stab hB_li
  constructor
  · rintro ⟨A, hBA, hA_stab, hA_li, hA_span⟩
    refine ⟨Submodule.span R (A \ B), A \ B, ?_, ?_, hA_li.mono Set.sdiff_subset, rfl⟩
    · rw [isCompl_iff]
      constructor
      · have hU : LinearIndepOn R id (B ∪ (A \ B)) := by
          rwa [Set.union_sdiff_cancel hBA]
        exact ((linearIndepOn_id_union_iff disjoint_sdiff_self_right).mp hU).2.2
      · rw [codisjoint_iff, ← Submodule.span_union, Set.union_sdiff_cancel hBA, hA_span]
    · intro g x ⟨hxA, hxnotB⟩
      refine ⟨hA_stab g x hxA, fun hgxB => hxnotB ?_⟩
      have h1 : ρ g⁻¹ (ρ g x) ∈ B := hB_stab g⁻¹ (ρ g x) hgxB
      have h2 : ρ g⁻¹ (ρ g x) = x := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rwa [h2] at h1
  · rintro ⟨N, C, hcompl, hC_stab, hC_li, hC_span⟩
    refine ⟨B ∪ C, Set.subset_union_left, ?_, ?_, ?_⟩
    · rintro g x (hxB | hxC)
      · exact Or.inl (hB_stab g x hxB)
      · exact Or.inr (hC_stab g x hxC)
    · rcases subsingleton_or_nontrivial R with hsub | hnt
      · rw [LinearIndepOn, linearIndependent_iff]
        intro l _
        exact Subsingleton.elim l 0
      · have hBC_disj : Disjoint B C := by
          rw [Set.disjoint_left]
          intro x hxB hxC
          have hx_inf : x ∈ Submodule.span R B ⊓ N :=
            ⟨Submodule.subset_span hxB, hC_span ▸ Submodule.subset_span hxC⟩
          rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hx_inf
          exact hB_li.ne_zero hxB hx_inf
        exact (linearIndepOn_id_union_iff hBC_disj).mpr
          ⟨hB_li, hC_li, hC_span ▸ hcompl.disjoint⟩
    · rw [Submodule.span_union, hC_span, hcompl.sup_eq_top]
