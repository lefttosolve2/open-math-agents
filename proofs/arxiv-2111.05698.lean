import OMAStatements.S_arxiv_2111_05698

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05698.main := by
  intro k t u v
  constructor
  · rintro ⟨σ, hσ⟩ i j
    rw [← hσ i, ← hσ j]
    exact σ.injective.eq_iff.symm
  · intro h
    classical
    let e1 : Set.range u ≃ Set.range v :=
      { toFun := fun x => ⟨v x.2.choose, x.2.choose, rfl⟩
        invFun := fun y => ⟨u y.2.choose, y.2.choose, rfl⟩
        left_inv := fun x => by
          apply Subtype.ext
          have hv : v (⟨v x.2.choose, x.2.choose, rfl⟩ : Set.range v).2.choose = v x.2.choose :=
            (⟨v x.2.choose, x.2.choose, rfl⟩ : Set.range v).2.choose_spec
          have hu : u (⟨v x.2.choose, x.2.choose, rfl⟩ : Set.range v).2.choose = u x.2.choose :=
            (h _ _).mpr hv
          exact hu.trans x.2.choose_spec
        right_inv := fun y => by
          apply Subtype.ext
          have hu : u (⟨u y.2.choose, y.2.choose, rfl⟩ : Set.range u).2.choose = u y.2.choose :=
            (⟨u y.2.choose, y.2.choose, rfl⟩ : Set.range u).2.choose_spec
          have hv : v (⟨u y.2.choose, y.2.choose, rfl⟩ : Set.range u).2.choose = v y.2.choose :=
            (h _ _).mp hu
          exact hv.trans y.2.choose_spec }
    have hcard_range : Fintype.card (Set.range u) = Fintype.card (Set.range v) :=
      Fintype.card_congr e1
    have hcard_compl : Fintype.card ((Set.range u)ᶜ : Set (Fin k)) =
        Fintype.card ((Set.range v)ᶜ : Set (Fin k)) := by
      have hu : Fintype.card (Set.range u) + Fintype.card ((Set.range u)ᶜ : Set (Fin k)) =
          Fintype.card (Fin k) := by
        rw [← Fintype.card_sum]
        exact Fintype.card_congr (Equiv.Set.sumCompl (Set.range u))
      have hv : Fintype.card (Set.range v) + Fintype.card ((Set.range v)ᶜ : Set (Fin k)) =
          Fintype.card (Fin k) := by
        rw [← Fintype.card_sum]
        exact Fintype.card_congr (Equiv.Set.sumCompl (Set.range v))
      omega
    let e2 : ((Set.range u)ᶜ : Set (Fin k)) ≃ ((Set.range v)ᶜ : Set (Fin k)) :=
      Fintype.equivOfCardEq hcard_compl
    let σ : Equiv.Perm (Fin k) :=
      (Equiv.Set.sumCompl (Set.range u)).symm.trans
        ((Equiv.sumCongr e1 e2).trans (Equiv.Set.sumCompl (Set.range v)))
    refine ⟨σ, fun i => ?_⟩
    have hmem : u i ∈ Set.range u := ⟨i, rfl⟩
    have hsymm : (Equiv.Set.sumCompl (Set.range u)).symm (u i) = Sum.inl ⟨u i, hmem⟩ :=
      Equiv.Set.sumCompl_symm_apply_of_mem hmem
    change (Equiv.Set.sumCompl (Set.range v))
      ((Equiv.sumCongr e1 e2) ((Equiv.Set.sumCompl (Set.range u)).symm (u i))) = v i
    rw [hsymm]
    change v hmem.choose = v i
    exact (h hmem.choose i).mp hmem.choose_spec
