import OMAStatements.S_mo_408532

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408532.main) := by
  intro h
  letI : TopologicalSpace (ZMod 1) := ⊥
  let _ : DiscreteTopology (ZMod 1) := ⟨rfl⟩
  have hc : ∀ a : ZMod 1, Continuous (fun b : ZMod 1 => a * b) ∧
      Continuous (fun b : ZMod 1 => b * a) := by
    intro a
    constructor <;> exact continuous_of_discreteTopology
  have hs : ∀ I : Set (ZMod 1), I.encard ≤ 2 := by
    intro I
    have hd : I.Subsingleton := fun _ _ _ _ => Subsingleton.elim _ _
    exact (Set.encard_le_one_iff_subsingleton.mpr hd).trans (by decide)
  obtain ⟨e, he, _⟩ := h (ZMod 1) hc (fun I _ _ => hs I)
  exact he (Subsingleton.elim _ _)
