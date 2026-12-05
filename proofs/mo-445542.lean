import OMAStatements.S_mo_445542

open OMA.S_mo_445542
open scoped BigOperators

private noncomputable def boundedCard (E : Type) [DecidableEq E] (r : ℕ) : Matroid E :=
  (IndepMatroid.ofFinset Set.univ (fun I : Finset E => I.card ≤ r) (by simp)
    (fun {_ _} h hsub => (Finset.card_le_card hsub).trans h)
    (by
      intro I J _ hJ hlt
      obtain ⟨e, he, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨e, he, hn, by rw [Finset.card_insert_of_notMem hn]; omega⟩)
    (fun {_} _ => Set.subset_univ _)).matroid

private theorem bounded_indep {E : Type} [DecidableEq E] (r : ℕ) (S : Finset E) :
    (boundedCard E r).Indep (S : Set E) ↔ S.card ≤ r := by
  unfold boundedCard
  rw [IndepMatroid.matroid_indep_iff]
  apply IndepMatroid.ofFinset_indep

private theorem bounded_ground {E : Type} [DecidableEq E] (r : ℕ) :
    (boundedCard E r).E = Set.univ := rfl

private theorem sum_girth {E F : Type} [DecidableEq E] [DecidableEq F]
    (r s : ℕ) (U : Finset (E ⊕ F)) :
    inducedGirth ((boundedCard E r).sum (boundedCard F s)) U =
      min (if r < U.toLeft.card then ((r + 1 : ℕ) : ℕ∞) else ⊤)
        (if s < U.toRight.card then ((s + 1 : ℕ) : ℕ∞) else ⊤) := by
  let M := (boundedCard E r).sum (boundedCard F s)
  have dep (D : Finset (E ⊕ F)) :
      ¬ M.Indep (D : Set (E ⊕ F)) ↔ r < D.toLeft.card ∨ s < D.toRight.card := by
    have hl : Sum.inl ⁻¹' (D : Set (E ⊕ F)) = (D.toLeft : Set E) := by ext; simp
    have hr : Sum.inr ⁻¹' (D : Set (E ⊕ F)) = (D.toRight : Set F) := by ext; simp
    rw [show M = _ from rfl, Matroid.sum_indep_iff, hl, hr, bounded_indep, bounded_indep]
    omega
  change inducedGirth M U = _
  unfold inducedGirth
  apply le_antisymm
  · apply le_min
    · split_ifs with h
      · obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
        have sub : t.disjSum (∅ : Finset F) ⊆ U :=
          Finset.disjSum_subset.mpr ⟨ht, Finset.empty_subset _⟩
        have hdep : ¬ M.Indep ((t.disjSum (∅ : Finset F)) : Set (E ⊕ F)) :=
          (dep _).mpr (Or.inl (by rw [Finset.toLeft_disjSum, hc]; omega))
        exact (iInf_le _ ⟨_, sub, hdep⟩).trans (by simp [hc])
      · exact le_top
    · split_ifs with h
      · obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
        have sub : (∅ : Finset E).disjSum t ⊆ U :=
          Finset.disjSum_subset.mpr ⟨Finset.empty_subset _, ht⟩
        have hdep : ¬ M.Indep (((∅ : Finset E).disjSum t) : Set (E ⊕ F)) :=
          (dep _).mpr (Or.inr (by rw [Finset.toRight_disjSum, hc]; omega))
        exact (iInf_le _ ⟨_, sub, hdep⟩).trans (by simp [hc])
      · exact le_top
  · apply le_iInf
    intro D
    rcases (dep D.val).mp D.property.2 with h | h
    · have h' := h.trans_le (Finset.card_le_card (Finset.toLeft_subset_toLeft D.property.1))
      refine (min_le_left _ _).trans ?_
      rw [if_pos h']
      exact_mod_cast (Nat.succ_le_of_lt h).trans Finset.card_toLeft_le
    · have h' := h.trans_le (Finset.card_le_card (Finset.toRight_subset_toRight D.property.1))
      refine (min_le_right _ _).trans ?_
      rw [if_pos h']
      exact_mod_cast (Nat.succ_le_of_lt h).trans Finset.card_toRight_le

theorem OMA.solution : type_of% @OMA.S_mo_445542.main := by
  constructor
  · intro E M U V h
    unfold inducedGirth
    apply le_iInf
    intro D
    let W : {T : Finset E // T ⊆ V ∧ ¬ M.Indep (T : Set E)} :=
      ⟨D.val, D.property.1.trans h, D.property.2⟩
    exact iInf_le (fun T => (T.val.card : ℕ∞)) W
  · let M := (boundedCard (Fin 3) 2).sum (boundedCard (Fin 2) 1)
    let A := (Finset.univ : Finset (Fin 3)).disjSum (∅ : Finset (Fin 2))
    let B := (∅ : Finset (Fin 3)).disjSum (Finset.univ : Finset (Fin 2))
    let C := (Finset.univ : Finset (Fin 3)).disjSum ({0} : Finset (Fin 2))
    let D := (Finset.univ : Finset (Fin 3)).disjSum ({1} : Finset (Fin 2))
    refine ⟨M, ?_, A, B, C, D, ?_, ?_⟩
    · ext (x | x) <;> simp [M, bounded_ground]
    · simp only [M, sum_girth, Finset.toLeft_union, Finset.toRight_union,
        Finset.toLeft_inter, Finset.toRight_inter, A, B, Finset.toLeft_disjSum,
        Finset.toRight_disjSum]
      decide
    · simp only [M, sum_girth, Finset.toLeft_union, Finset.toRight_union,
        Finset.toLeft_inter, Finset.toRight_inter, C, D, Finset.toLeft_disjSum,
        Finset.toRight_disjSum]
      decide
