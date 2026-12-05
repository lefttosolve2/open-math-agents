import OMAStatements.S_mo_299088

-- Problem: mo-299088
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_299088.main := by
  intro G _
  classical
  constructor
  · intro h a b c d
    have hm := h (Subgroup.closure (({a, b, c, d} : Finset G) : Set G))
      ⟨{a, b, c, d}, Finset.card_le_four, rfl⟩
    have ha : a ∈ Subgroup.closure (({a, b, c, d} : Finset G) : Set G) :=
      Subgroup.subset_closure (by simp)
    have hb : b ∈ Subgroup.closure (({a, b, c, d} : Finset G) : Set G) :=
      Subgroup.subset_closure (by simp)
    have hc : c ∈ Subgroup.closure (({a, b, c, d} : Finset G) : Set G) :=
      Subgroup.subset_closure (by simp)
    have hd : d ∈ Subgroup.closure (({a, b, c, d} : Finset G) : Set G) :=
      Subgroup.subset_closure (by simp)
    have h1 := congrArg Subtype.val (hm ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩)
    simpa [commutatorElement_def] using h1
  · intro h H _ a b c d
    apply Subtype.ext
    have h1 := h a b c d
    simpa [commutatorElement_def] using h1
