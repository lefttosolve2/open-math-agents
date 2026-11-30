import OMAStatements.S_mo_483987

private theorem exists_ultrafilter_avoiding_finite_joins {A : Type*} [BooleanAlgebra A]
    (B : Set A) (hB : ∀ s : Finset A, (∀ a ∈ s, a ∈ B) → s.sup id ≠ ⊤) :
    ∃ U : Order.PFilter A, IsCoatom U ∧ ∀ a ∈ U, a ∉ B := by
  classical
  let I : Order.Ideal A :=
    { carrier := {a | ∃ s : Finset A, (∀ b ∈ s, b ∈ B) ∧ a ≤ s.sup id}
      lower' := fun _ _ hab ⟨s, hs, hbs⟩ => ⟨s, hs, hab.trans hbs⟩
      nonempty' := ⟨⊥, ∅, by simp, bot_le⟩
      directed' := by
        rintro a ⟨s, hs, ha⟩ b ⟨t, ht, hb⟩
        refine ⟨(s ∪ t).sup id, ⟨s ∪ t, ?_, le_rfl⟩, ?_, ?_⟩
        · intro c hc
          exact (Finset.mem_union.mp hc).elim (hs c) (ht c)
        · rw [Finset.sup_union]
          exact ha.trans le_sup_left
        · rw [Finset.sup_union]
          exact hb.trans le_sup_right }
  have hI : I.IsProper := by
    apply Order.Ideal.isProper_iff_top_notMem.mpr
    rintro ⟨s, hs, htop⟩
    exact hB s hs (top_unique htop)
  obtain ⟨J, hIJ, hJmax⟩ := hI.exists_le_maximal
  let _ : J.IsMaximal := hJmax
  have hJprime : J.IsPrime := inferInstance
  let pair := hJprime.toPrimePair
  have mem_filter (a : A) : a ∈ pair.F ↔ a ∉ J := by
    change a ∈ (pair.F : Set A) ↔ a ∈ (pair.I : Set A)ᶜ
    rw [pair.compl_I_eq_F]
  have hU : IsCoatom pair.F := by
    refine ⟨?_, ?_⟩
    · intro htop
      have hbot : (⊥ : A) ∈ pair.F := by
        rw [htop]
        exact Set.mem_univ _
      exact (mem_filter ⊥).mp hbot J.bot_mem
    · intro V hFV
      obtain ⟨a, haV, haF⟩ := SetLike.exists_of_lt hFV
      have haJ : a ∈ J := by
        by_contra h
        exact haF ((mem_filter a).mpr h)
      have hacF : aᶜ ∈ pair.F := (mem_filter aᶜ).mpr (hJprime.toIsProper.notMem_of_compl_mem
        (by simpa only [compl_compl] using haJ))
      have hbot : (⊥ : A) ∈ V := by
        simpa only [inf_compl_eq_bot] using Order.PFilter.inf_mem haV (hFV.le hacF)
      exact SetLike.ext fun b =>
        ⟨fun _ => Set.mem_univ _, fun _ => Order.PFilter.mem_of_le bot_le hbot⟩
  refine ⟨pair.F, hU, fun a ha haB => (mem_filter a).mp ha (hIJ ?_)⟩
  exact ⟨{a}, by simpa only [Finset.mem_singleton, forall_eq] using haB, by simp⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483987.main) := by
  classical
  rintro ⟨A, hA, K, hK, f, _, _, _, _, hcompact, hfree⟩
  let _ : BooleanAlgebra A := hA
  let _ : Infinite K := hK
  let x : K := Classical.choice (inferInstance : Nonempty K)
  let B : Set A := {a | ∃ S ∈ f a, x ∉ S}
  have hB : ∀ s : Finset A, (∀ a ∈ s, a ∈ B) → s.sup id ≠ ⊤ := by
    intro s hs htop
    let e := Fintype.equivFin {a : A // a ∈ s}
    let a : Fin (Fintype.card {a : A // a ∈ s}) → A := fun i => (e.symm i).val
    have hcover : Finset.univ.sup a = ⊤ := by
      apply top_unique
      rw [← htop]
      apply Finset.sup_le
      intro b hb
      have he : a (e ⟨b, hb⟩) = b := congrArg Subtype.val (e.symm_apply_apply ⟨b, hb⟩)
      rw [← he]
      exact Finset.le_sup (f := a) (Finset.mem_univ (e ⟨b, hb⟩))
    have hchoices : ∀ i, ∃ S ∈ f (a i), x ∉ S := fun i => hs _ (e.symm i).property
    choose S hS hxS using hchoices
    have hx : x ∈ ⋃ i, S i := by
      rw [hcompact _ a S hcover hS]
      exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact hxS i hi
  obtain ⟨U, hU, havoid⟩ := exists_ultrafilter_avoiding_finite_joins B hB
  have hx : x ∈ ⋂ a ∈ (U : Set A), ⋂ S ∈ f a, S := by
    simp only [Set.mem_iInter]
    intro a ha S hS
    by_contra hxS
    exact havoid a ha ⟨S, hS, hxS⟩
  rw [hfree U hU] at hx
  exact hx
