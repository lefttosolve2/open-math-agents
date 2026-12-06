import OMAStatements.S_mo_431352
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431352.main := by
  intro R G M _ _ _ _ _ _ ρ _ B hB_stab hB_li
  constructor
  · rintro ⟨A, hBA, hA_stab, hA_li, hA_span⟩
    refine ⟨Submodule.span R (A \ B), A \ B, ?_, ?_, ?_, rfl⟩
    · constructor
      · -- Disjoint (span R B) (span R (A \ B))
        classical
        rw [Submodule.disjoint_def]
        intro x hxB hxC
        rw [Submodule.mem_span_set] at hxB hxC
        obtain ⟨cB, hcB_supp, hcB_sum⟩ := hxB
        obtain ⟨cC, hcC_supp, hcC_sum⟩ := hxC
        have hsum_zero : ((cB - cC).sum fun m r => r • m) = 0 := by
          rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _)]
          simp [hcB_sum, hcC_sum]
        have hsupp_sub : ↑(cB - cC).support ⊆ A := by
          intro m hm
          have hmem := Finsupp.support_sub hm
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact hBA (hcB_supp h1)
          · exact (hcC_supp h2).1
        have hzero_coeff : cB - cC = 0 := by
          rw [linearIndepOn_iff] at hA_li
          have hmem_l : cB - cC ∈ Finsupp.supported R R A := by
            rw [Finsupp.mem_supported]
            exact hsupp_sub
          have hlc : Finsupp.linearCombination R id (cB - cC) = 0 := by
            simpa [Finsupp.linearCombination_apply] using hsum_zero
          exact hA_li (cB - cC) hmem_l hlc
        have hcb_eq_cc : cB = cC := sub_eq_zero.mp hzero_coeff
        have hcB_zero : cB = 0 := by
          ext m
          by_cases hm : m ∈ cB.support
          · exfalso
            have hmB : m ∈ B := hcB_supp hm
            have hmC : m ∈ A \ B := hcC_supp (hcb_eq_cc ▸ hm)
            exact hmC.2 hmB
          · exact Finsupp.notMem_support_iff.mp hm
        rw [← hcB_sum, hcB_zero]
        simp
      · -- Codisjoint (span R B) (span R (A \ B))
        rw [codisjoint_iff, ← Submodule.span_union, Set.union_sdiff_cancel hBA, hA_span]
    · -- Stable ρ (A \ B)
      intro g x ⟨hxA, hxnotB⟩
      refine ⟨hA_stab g x hxA, ?_⟩
      intro hgxB
      have hxB : x ∈ B := by
        have hinv := hB_stab g⁻¹ (ρ g x) hgxB
        simpa [← map_mul, Module.End.mul_apply] using hinv
      exact hxnotB hxB
    · -- LinearIndepOn R id (A \ B)
      exact hA_li.mono Set.sdiff_subset
  · rintro ⟨N, C, hcompl, hC_stab, hC_li, hC_span⟩
    refine ⟨B ∪ C, Set.subset_union_left, ?_, ?_, ?_⟩
    · -- Stable ρ (B ∪ C)
      intro g x hx
      rcases hx with hxB | hxC
      · exact Or.inl (hB_stab g x hxB)
      · exact Or.inr (hC_stab g x hxC)
    · -- LinearIndepOn R id (B ∪ C)
      have hdisj_span : Disjoint (Submodule.span R B) (Submodule.span R C) := by
        simpa [hC_span] using hcompl.disjoint
      rw [linearIndepOn_iff] at hB_li hC_li ⊢
      intro l hl_supp hl_zero
      classical
      let lB : M →₀ R := l.filter (· ∈ B)
      let lC : M →₀ R := l.filter (fun m => m ∉ B)
      have hl_eq : l = lB + lC := by
        ext m
        by_cases hm : m ∈ B <;> simp [lB, lC]
      have hlB_supp : ↑lB.support ⊆ B := by
        intro m hm
        rw [Finset.mem_coe, Finsupp.mem_support_iff] at hm
        by_contra hnot
        exact hm (Finsupp.filter_apply_neg (fun x => x ∈ B) l hnot)
      have hlB_mem : lB ∈ Finsupp.supported R R B := by
        rw [Finsupp.mem_supported]
        exact hlB_supp
      have hlC_supp : ↑lC.support ⊆ C := by
        intro m hm
        rw [Finset.mem_coe, Finsupp.mem_support_iff] at hm
        have hnotB : m ∉ B := by
          intro hB
          exact hm (Finsupp.filter_apply_neg (fun x => x ∉ B) l (by simp [hB]))
        have hlm : l m ≠ 0 := by
          rwa [Finsupp.filter_apply_pos (fun x => x ∉ B) l hnotB] at hm
        have hm_bc : m ∈ B ∪ C := by
          rw [Finsupp.mem_supported] at hl_supp
          exact hl_supp (Finsupp.mem_support_iff.mpr hlm)
        rcases hm_bc with hmB | hmC
        · exact absurd hmB hnotB
        · exact hmC
      have hlC_mem : lC ∈ Finsupp.supported R R C := by
        rw [Finsupp.mem_supported]
        exact hlC_supp
      have hsumB_mem : Finsupp.linearCombination R id lB ∈ Submodule.span R B := by
        rw [Submodule.mem_span_set]
        exact ⟨lB, hlB_supp, rfl⟩
      have hsumC_mem : Finsupp.linearCombination R id lC ∈ Submodule.span R C := by
        rw [Submodule.mem_span_set]
        exact ⟨lC, hlC_supp, rfl⟩
      have hadd_zero : Finsupp.linearCombination R id lB + Finsupp.linearCombination R id lC = 0 := by
        rw [← map_add, ← hl_eq, hl_zero]
      have hsumB_in_C : Finsupp.linearCombination R id lB ∈ Submodule.span R C := by
        have : Finsupp.linearCombination R id lB = -(Finsupp.linearCombination R id lC) :=
          eq_neg_of_add_eq_zero_left hadd_zero
        rw [this]
        exact Submodule.neg_mem _ hsumC_mem
      have hsumB_zero : Finsupp.linearCombination R id lB = 0 :=
        Submodule.disjoint_def.mp hdisj_span _ hsumB_mem hsumB_in_C
      have hsumC_zero : Finsupp.linearCombination R id lC = 0 := by
        simpa [hsumB_zero] using hadd_zero
      have hlB_zero : lB = 0 := hB_li lB hlB_mem hsumB_zero
      have hlC_zero : lC = 0 := hC_li lC hlC_mem hsumC_zero
      rw [hl_eq, hlB_zero, hlC_zero, add_zero]
    · -- span R (B ∪ C) = ⊤
      rw [Submodule.span_union, hC_span, hcompl.sup_eq_top]
