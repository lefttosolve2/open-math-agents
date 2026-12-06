import OMAStatements.S_mo_279790

theorem OMA.solution : type_of% @OMA.S_mo_279790.main := by
  intro k L _ _ _ _ K
  have hpart2 : Algebra.trdeg k K = 1 → ∀ t : K, Transcendental k t →
      Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) K := by
    intro htr t ht
    have hind : AlgebraicIndepOn k id ({t} : Set K) := by
      have h1 : AlgebraicIndependent k (fun _ : Unit => t) :=
        algebraicIndependent_unique_type_iff.mpr ht
      have h2 : AlgebraicIndependent k ((↑) : ({t} : Set K) → K) := by
        let e : ({t} : Set K) ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ => ⟨t, Set.mem_singleton t⟩
            left_inv := fun ⟨x, hx⟩ => Subtype.ext (Set.mem_singleton_iff.mp hx).symm
            right_inv := fun ⟨⟩ => rfl }
        have hcomp : ((↑) : ({t} : Set K) → K) = (fun _ : Unit => t) ∘ e := by
          funext ⟨x, hx⟩
          exact Set.mem_singleton_iff.mp hx
        rw [hcomp]
        exact AlgebraicIndependent.comp h1 e e.injective
      exact h2
    obtain ⟨s, hts, hs⟩ := exists_isTranscendenceBasis_superset hind
    have hcard : Cardinal.mk s = 1 := by
      rw [hs.cardinalMk_eq_trdeg, htr]
    have hsub : s.Subsingleton := by
      rw [← Cardinal.mk_le_one_iff_set_subsingleton]
      exact hcard.le
    have hseq : s = {t} := Set.Subset.antisymm
      (fun x hx => Set.mem_singleton_iff.mpr (hsub hx (hts (Set.mem_singleton t)))) hts
    have htb_unit : IsTranscendenceBasis k (fun _ : Unit => t) := by
      let e : Unit ≃ s :=
        { toFun := fun _ => ⟨t, hts (Set.mem_singleton t)⟩
          invFun := fun _ => ()
          left_inv := fun ⟨⟩ => rfl
          right_inv := fun ⟨x, hx⟩ => Subtype.ext (hsub (hts (Set.mem_singleton t)) hx) }
      have hcomp : (fun _ : Unit => t) = ((↑) : s → K) ∘ e := rfl
      rw [hcomp]
      exact hs.comp_equiv e
    exact htb_unit.isAlgebraic_field
  refine ⟨⟨?_, ?_⟩, hpart2⟩
  · intro htr
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
    have hcard : Cardinal.mk s = 1 := by
      rw [hs.cardinalMk_eq_trdeg, htr]
    have hne : s.Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hcard]
      exact one_ne_zero
    obtain ⟨t, ht_mem⟩ := hne
    have ht_trans : Transcendental k t := AlgebraicIndependent.transcendental hs.1 ⟨t, ht_mem⟩
    exact ⟨t, ht_trans, hpart2 htr t ht_trans⟩
  · rintro ⟨t, ht, halg⟩
    let x : Unit → K := fun _ => t
    have hx_ind : AlgebraicIndependent k x := algebraicIndependent_unique_type_iff.mpr ht
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (IntermediateField.adjoin k (Set.range x)) K
    have hs_empty : IsEmpty s := hs.isEmpty_iff_isAlgebraic.mpr halg
    have htb_empty_alg :
        IsTranscendenceBasis (Algebra.adjoin k (Set.range x)) ((↑) : s → K) :=
      (IntermediateField.isTranscendenceBasis_adjoin_iff (F := k) (s := Set.range x)).mp hs
    have halg_sub : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K :=
      htb_empty_alg.isEmpty_iff_isAlgebraic.mp hs_empty
    have htb : IsTranscendenceBasis k x :=
      hx_ind.isTranscendenceBasis_iff_isAlgebraic.mpr halg_sub
    rw [← htb.cardinalMk_eq_trdeg]
    simp
