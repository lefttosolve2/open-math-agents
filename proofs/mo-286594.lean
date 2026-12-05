import OMAStatements.S_mo_286594

-- Problem: mo-286594
-- Upstream: formal-conjectures statements/mo-286594.lean (declaration OMA.S_mo_286594.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. if no set has its complement in s, s and its complement image are disjoint, so 2|s| <= 2^n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := by
  intro n s hs
  by_contra hcon
  have hdisj : Disjoint s (s.image (fun a => aᶜ)) := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb'
    exact hcon ⟨a, ha, aᶜ, hb, fun i => by simp⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [Finset.card_image_of_injective _ compl_injective] at hcard
  have hle : (s ∪ s.image (fun a => aᶜ)).card ≤ 2 ^ n := by
    calc _ ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp [Finset.card_univ, Fintype.card_finset]
  omega
