import OMAStatements.S_mo_302574

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA_mo_302574_Proof

private abbrev indepM (I : Finset (Fin 4)) : Prop :=
  ¬ ({0, 1, 2} ⊆ I)

private abbrev indepN (I : Finset (Fin 4)) : Prop :=
  I.card ≤ 2 ∧ I ≠ {0, 1}

private lemma indepM_empty : indepM ∅ := by decide
private lemma indepM_subset : ∀ ⦃I J : Finset (Fin 4)⦄, indepM J → I ⊆ J → indepM I := by decide
private lemma indepM_aug :
    ∀ ⦃I J : Finset (Fin 4)⦄, indepM I → indepM J → I.card < J.card →
      ∃ e ∈ J, e ∉ I ∧ indepM (insert e I) := by decide

private lemma indepN_empty : indepN ∅ := by decide
private lemma indepN_subset : ∀ ⦃I J : Finset (Fin 4)⦄, indepN J → I ⊆ J → indepN I := by decide
private lemma indepN_aug :
    ∀ ⦃I J : Finset (Fin 4)⦄, indepN I → indepN J → I.card < J.card →
      ∃ e ∈ J, e ∉ I ∧ indepN (insert e I) := by decide

private lemma indepN_imp_indepM : ∀ I : Finset (Fin 4), indepN I → indepM I := by decide

private lemma baseM_contains_baseN :
    ∀ B : Finset (Fin 4),
      (indepM B ∧ ∀ e : Fin 4, e ∉ B → ¬ indepM (insert e B)) →
      ∃ B' : Finset (Fin 4),
        B' ⊆ B ∧ indepN B' ∧ ∀ e : Fin 4, e ∉ B' → ¬ indepN (insert e B') := by
  decide

private lemma flatN_pair :
    ∀ I : Finset (Fin 4),
      I ⊆ {0, 1} →
      indepN I →
      (∀ e ∈ ({0, 1} : Finset (Fin 4)), indepN (insert e I) → e ∈ I) →
      ∀ x : Fin 4, x ∉ ({0, 1} : Finset (Fin 4)) → indepN (insert x I) := by
  decide

private def matM : Matroid (Fin 4) :=
  (IndepMatroid.ofFinset (Set.univ : Set (Fin 4)) indepM
    indepM_empty indepM_subset indepM_aug (fun _ _ ↦ Set.subset_univ _)).matroid

private def matN : Matroid (Fin 4) :=
  (IndepMatroid.ofFinset (Set.univ : Set (Fin 4)) indepN
    indepN_empty indepN_subset indepN_aug (fun _ _ ↦ Set.subset_univ _)).matroid

private lemma matM_indep_coe (I : Finset (Fin 4)) : matM.Indep (I : Set (Fin 4)) ↔ indepM I := by
  simp [matM]

private lemma matN_indep_coe (I : Finset (Fin 4)) : matN.Indep (I : Set (Fin 4)) ↔ indepN I := by
  simp [matN]

private lemma matM_condition_matN : OMA.S_mo_302574.Condition matM matN := by
  classical
  intro X Y _ _ hNX hMY
  constructor
  · rw [← Set.coe_toFinset X] at hNX ⊢
    exact (matM_indep_coe _).mpr (indepN_imp_indepM _ ((matN_indep_coe _).mp hNX))
  · obtain ⟨B, hB, hBY⟩ := hMY.exists_isBase_subset
    have hB_ind : indepM B.toFinset := by
      have h := hB.indep
      rw [← Set.coe_toFinset B] at h
      exact (matM_indep_coe _).mp h
    have hB_max : ∀ e : Fin 4, e ∉ B.toFinset → ¬ indepM (insert e B.toFinset) := by
      intro e he h_ins
      have heB : e ∉ B := by simpa using he
      have h_ind : matM.Indep (insert e B) := by
        have : (↑(insert e B.toFinset) : Set (Fin 4)) = insert e B := by simp
        rw [← this]
        exact (matM_indep_coe _).mpr h_ins
      have hdep := hB.dep_of_insert heB (by simp [matM])
      exact hdep.not_indep h_ind
    obtain ⟨B', hB'B, hB'ind, hB'max⟩ := baseM_contains_baseN B.toFinset ⟨hB_ind, hB_max⟩
    have hB'_base : matN.IsBase (B' : Set (Fin 4)) := by
      refine ((matN_indep_coe B').mpr hB'ind).isBase_of_maximal ?_
      intro J hJ hB'J
      refine Set.Subset.antisymm hB'J fun e heJ ↦ ?_
      by_contra heB'
      have h_ins_sub : (↑(insert e B') : Set (Fin 4)) ⊆ J := by
        rw [Finset.coe_insert]
        exact Set.insert_subset heJ hB'J
      have h_ins_ind : indepN (insert e B') :=
        (matN_indep_coe _).mp (hJ.subset h_ins_sub)
      exact hB'max e (by simpa using heB') h_ins_ind
    have hB'Y : (B' : Set (Fin 4)) ⊆ Y := by
      intro e he
      exact hBY (Set.mem_toFinset.mp (hB'B he))
    exact hB'_base.spanning.superset hB'Y (Set.subset_univ _)

private lemma not_isQuotient_matM_matN : ¬ OMA.S_mo_302574.IsQuotient matM matN := by
  classical
  intro hQ
  have hflatN : matN.IsFlat ({0, 1} : Set (Fin 4)) := by
    refine ⟨?_, Set.subset_univ _⟩
    intro I X hIF hIX
    have hI_sub : I.toFinset ⊆ {0, 1} := by
      intro e he
      have : e ∈ ({0, 1} : Set (Fin 4)) := hIF.subset (Set.mem_toFinset.mp he)
      simpa using this
    have hI_ind : indepN I.toFinset := by
      have h := hIF.indep
      rw [← Set.coe_toFinset I] at h
      exact (matN_indep_coe _).mp h
    have hI_max : ∀ e ∈ ({0, 1} : Finset (Fin 4)), indepN (insert e I.toFinset) → e ∈ I.toFinset := by
      intro e he h_ins
      have he_set : e ∈ ({0, 1} : Set (Fin 4)) := by simpa using he
      have h_ind : matN.Indep (insert e I) := by
        have : (↑(insert e I.toFinset) : Set (Fin 4)) = insert e I := by simp
        rw [← this]
        exact (matN_indep_coe _).mpr h_ins
      exact Set.mem_toFinset.mpr (hIF.mem_of_insert_indep he_set h_ind)
    intro x hxX
    by_contra hx01
    have hx_not : x ∉ ({0, 1} : Finset (Fin 4)) := by simpa using hx01
    have h_ins_ind : matN.Indep (insert x I) := by
      have : (↑(insert x I.toFinset) : Set (Fin 4)) = insert x I := by simp
      rw [← this]
      exact (matN_indep_coe _).mpr (flatN_pair I.toFinset hI_sub hI_ind hI_max x hx_not)
    exact hx01 (hIF.subset (hIX.mem_of_insert_indep hxX h_ins_ind))
  have hflatM : matM.IsFlat ({0, 1} : Set (Fin 4)) := hQ _ hflatN
  have h01_ind : matM.Indep ({0, 1} : Set (Fin 4)) := by
    have : (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) = {0, 1} := by simp
    rw [← this]
    exact (matM_indep_coe _).mpr (by decide)
  have h012_dep : matM.Dep (insert (2 : Fin 4) ({0, 1} : Set (Fin 4))) := by
    refine ⟨?_, Set.subset_univ _⟩
    intro h_ind
    have : (({2, 0, 1} : Finset (Fin 4)) : Set (Fin 4)) = insert (2 : Fin 4) ({0, 1} : Set (Fin 4)) := by
      simp
    rw [← this] at h_ind
    exact absurd ((matM_indep_coe _).mp h_ind) (by decide)
  have hbasis1 : matM.IsBasis ({0, 1} : Set (Fin 4)) ({0, 1} : Set (Fin 4)) :=
    h01_ind.isBasis_self
  have hbasis2 : matM.IsBasis ({0, 1} : Set (Fin 4)) (insert (2 : Fin 4) ({0, 1} : Set (Fin 4))) :=
    h01_ind.isBasis_insert_iff.mpr (Or.inl h012_dep)
  have hsub := hflatM.subset_of_isBasis_of_isBasis hbasis1 hbasis2
  have h2mem : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := hsub (Set.mem_insert _ _)
  simp at h2mem

end OMA_mo_302574_Proof

theorem OMA.solution : type_of% @OMA.S_mo_302574.main := by
  intro h
  have hiff := h (Fin 4) OMA_mo_302574_Proof.matM OMA_mo_302574_Proof.matN rfl Set.finite_univ
  exact OMA_mo_302574_Proof.not_isQuotient_matM_matN
    (hiff.mp OMA_mo_302574_Proof.matM_condition_matN)
