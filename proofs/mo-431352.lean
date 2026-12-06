import OMAStatements.S_mo_431352

open OMA.S_mo_431352

theorem OMA.solution : type_of% @OMA.S_mo_431352.main := by
  intro R G M _ _ _ _ _ _ ρ _ B hB_stab hB_ind
  constructor
  · rintro ⟨A, hBA, hA_stab, hA_ind, hA_span⟩
    refine ⟨Submodule.span R (A \ B), A \ B, ?_, ?_, ?_, rfl⟩
    · constructor
      · rw [Submodule.disjoint_def]
        intro x hxB hxC
        rw [Submodule.mem_span_set'] at hxB hxC
        obtain ⟨n₁, c₁, f₁, rfl⟩ := hxB
        obtain ⟨n₂, c₂, f₂, hCeq⟩ := hxC
        have hlin : LinearIndependent R (fun a : A => a.val) := hA_ind
        let u : A →₀ R :=
          (∑ i : Fin n₁, Finsupp.single ⟨(f₁ i).val, hBA (f₁ i).prop⟩ (c₁ i)) -
          (∑ j : Fin n₂, Finsupp.single ⟨(f₂ j).val, (f₂ j).prop.1⟩ (c₂ j))
        have hcomb : Finsupp.linearCombination R (fun a : A => a.val) u = 0 := by
          simp only [u, map_sub, map_sum, Finsupp.linearCombination_single]
          rw [hCeq, sub_self]
        have hu0 : u = 0 := (linearIndependent_iff.mp hlin) u hcomb
        have hc1_zero : ∀ a : A, a.val ∈ B →
            (∑ i : Fin n₁, Finsupp.single ⟨(f₁ i).val, hBA (f₁ i).prop⟩ (c₁ i)) a = 0 := by
          intro a haB
          have h0 := congr_arg (fun f : A →₀ R => f a) hu0
          simp only [u, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at h0
          have h2 : (∑ j : Fin n₂, Finsupp.single ⟨(f₂ j).val, (f₂ j).prop.1⟩ (c₂ j)) a = 0 := by
            rw [Finsupp.finsetSum_apply]
            apply Finset.sum_eq_zero
            intro j _
            apply Finsupp.single_eq_of_ne
            intro heq
            have : (f₂ j).val = a.val := (congr_arg Subtype.val heq).symm
            exact (f₂ j).prop.2 (this ▸ haB)
          rw [h2, sub_zero] at h0
          exact h0
        have huB : (∑ i : Fin n₁, Finsupp.single (⟨(f₁ i).val, hBA (f₁ i).prop⟩ : A) (c₁ i)) = 0 := by
          ext a
          by_cases haB : a.val ∈ B
          · exact hc1_zero a haB
          · rw [Finsupp.finsetSum_apply]
            apply Finset.sum_eq_zero
            intro i _
            apply Finsupp.single_eq_of_ne
            intro heq
            have : (f₁ i).val = a.val := (congr_arg Subtype.val heq).symm
            exact haB (this ▸ (f₁ i).prop)
        have := congr_arg (Finsupp.linearCombination R (fun a : A => a.val)) huB
        simp only [map_sum, Finsupp.linearCombination_single, map_zero] at this
        exact this
      · rw [codisjoint_iff, ← Submodule.span_union, Set.union_sdiff_cancel hBA, hA_span]
    · intro g x hx
      refine ⟨hA_stab g x hx.1, fun hgxB => hx.2 ?_⟩
      have hinv := hB_stab g⁻¹ (ρ g x) hgxB
      simpa [← map_mul] using hinv
    · exact hA_ind.mono Set.sdiff_subset
  · rintro ⟨N, C, hcompl, hC_stab, hC_ind, hC_span⟩
    refine ⟨B ∪ C, Set.subset_union_left, ?_, ?_, ?_⟩
    · intro g x hx
      rcases hx with hxB | hxC
      · exact Or.inl (hB_stab g x hxB)
      · exact Or.inr (hC_stab g x hxC)
    · have hdisj : Disjoint (Submodule.span R B) (Submodule.span R C) := hC_span ▸ hcompl.disjoint
      rw [LinearIndepOn, linearIndependent_iff]
      intro l hl
      by_cases hR : Nontrivial R
      · haveI := hR
        have hBC_disj : Disjoint B C := by
          rw [Set.disjoint_left]
          intro x hxB hxC
          have hx0 : x = 0 := by
            have hmem : x ∈ Submodule.span R B ⊓ Submodule.span R C :=
              ⟨Submodule.subset_span hxB, Submodule.subset_span hxC⟩
            rw [hdisj.eq_bot] at hmem
            exact hmem
          exact hB_ind.ne_zero hxB hx0
        let lB : B →₀ R := l.comapDomain (fun b : B => (⟨b.val, Or.inl b.prop⟩ : ↥(B ∪ C)))
          (fun b₁ _ b₂ _ h => Subtype.ext (congr_arg (Subtype.val : ↥(B ∪ C) → M) h))
        let lC : C →₀ R := l.comapDomain (fun c : C => (⟨c.val, Or.inr c.prop⟩ : ↥(B ∪ C)))
          (fun c₁ _ c₂ _ h => Subtype.ext (congr_arg (Subtype.val : ↥(B ∪ C) → M) h))
        have hsplit : Finsupp.linearCombination R (fun x : ↥(B ∪ C) => x.val) l =
            Finsupp.linearCombination R (fun b : B => b.val) lB +
            Finsupp.linearCombination R (fun c : C => c.val) lC := by
          classical
          simp only [Finsupp.linearCombination_apply, Finsupp.sum]
          have hpart : l.support =
              (lB.support.map ⟨fun b : B => ⟨b.val, Or.inl b.prop⟩,
                fun _ _ h => Subtype.ext (congr_arg (Subtype.val : ↥(B ∪ C) → M) h)⟩) ∪
              (lC.support.map ⟨fun c : C => ⟨c.val, Or.inr c.prop⟩,
                fun _ _ h => Subtype.ext (congr_arg (Subtype.val : ↥(B ∪ C) → M) h)⟩) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
              Finsupp.mem_support_iff, lB, lC]
            constructor
            · intro hx
              rcases x.prop with hxB | hxC
              · exact Or.inl ⟨⟨x.val, hxB⟩, hx, Subtype.ext rfl⟩
              · exact Or.inr ⟨⟨x.val, hxC⟩, hx, Subtype.ext rfl⟩
            · rintro (⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩) <;> exact ‹_›
          have hsupp_disj : Disjoint
              (lB.support.map ⟨fun b : B => ⟨b.val, Or.inl b.prop⟩,
                fun _ _ h => Subtype.ext (congr_arg (Subtype.val : ↥(B ∪ C) → M) h)⟩)
              (lC.support.map ⟨fun c : C => ⟨c.val, Or.inr c.prop⟩,
                fun _ _ h => Subtype.ext (congr_arg (Subtype.val : ↥(B ∪ C) → M) h)⟩) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_map] at hx1 hx2
            obtain ⟨b, _, rfl⟩ := hx1
            obtain ⟨c, _, heq⟩ := hx2
            have : b.val = c.val := (congr_arg (Subtype.val : ↥(B ∪ C) → M) heq).symm
            exact Set.disjoint_left.mp hBC_disj b.prop (this ▸ c.prop)
          rw [hpart, Finset.sum_union hsupp_disj, Finset.sum_map, Finset.sum_map]
          rfl
        change Finsupp.linearCombination R (fun x : ↥(B ∪ C) => x.val) l = 0 at hl
        rw [hsplit] at hl
        have hmemB : Finsupp.linearCombination R (fun b : B => b.val) lB ∈ Submodule.span R B := by
          rw [Finsupp.linearCombination_apply]
          exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span b.prop)
        have hmemC : Finsupp.linearCombination R (fun c : C => c.val) lC ∈ Submodule.span R C := by
          rw [Finsupp.linearCombination_apply]
          exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span c.prop)
        have hneg : Finsupp.linearCombination R (fun b : B => b.val) lB =
            -(Finsupp.linearCombination R (fun c : C => c.val) lC) := eq_neg_of_add_eq_zero_left hl
        have hboth : Finsupp.linearCombination R (fun b : B => b.val) lB ∈
            Submodule.span R B ⊓ Submodule.span R C :=
          ⟨hmemB, hneg ▸ Submodule.neg_mem _ hmemC⟩
        rw [hdisj.eq_bot] at hboth
        have hB0 : Finsupp.linearCombination R (fun b : B => b.val) lB = 0 := hboth
        have hC0 : Finsupp.linearCombination R (fun c : C => c.val) lC = 0 := by
          rw [hB0, zero_add] at hl; exact hl
        have hlB0 : lB = 0 := (linearIndependent_iff.mp hB_ind) lB hB0
        have hlC0 : lC = 0 := (linearIndependent_iff.mp hC_ind) lC hC0
        ext x
        rcases x.prop with hxB | hxC
        · exact congr_arg (fun f : B →₀ R => f ⟨x.val, hxB⟩) hlB0
        · exact congr_arg (fun f : C →₀ R => f ⟨x.val, hxC⟩) hlC0
      · haveI : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
        exact Subsingleton.elim l 0
    · rw [Submodule.span_union, hC_span, hcompl.sup_eq_top]
