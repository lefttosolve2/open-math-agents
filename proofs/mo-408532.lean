import OMAStatements.S_mo_408532

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408532.main) := by
  intro h
  letI : TopologicalSpace (ZMod 1) := ⊥
  letI : DiscreteTopology (ZMod 1) := ⟨rfl⟩
  obtain ⟨e, he, _⟩ := h (ZMod 1) (fun _ => ⟨continuous_of_discreteTopology, continuous_of_discreteTopology⟩) (by
    intro I _ _
    calc
      I.encard ≤ (Set.univ : Set (ZMod 1)).encard := Set.encard_mono (Set.subset_univ I)
      _ ≤ 2 := by simp [Set.encard_univ, ENat.card_eq_coe_fintype_card])
  exact he (Subsingleton.elim _ _)
