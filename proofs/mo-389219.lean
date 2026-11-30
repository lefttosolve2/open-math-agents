import OMAStatements.S_mo_389219

open OMA.S_mo_389219

theorem OMA.solution : type_of% @OMA.S_mo_389219.main := by
  let G : ℂ × ℂ → ℂ × ℂ := fun p => (p.2, 5 * (p.2 ^ 2 - 1 - p.1))
  have hleft : Function.LeftInverse G F := by
    intro p
    rcases p with ⟨z, w⟩
    apply Prod.ext <;> simp [F, G] <;> ring
  have hright : Function.RightInverse G F := by
    intro p
    rcases p with ⟨z, w⟩
    apply Prod.ext <;> simp [F, G] <;> ring
  intro n
  obtain ⟨p, hp⟩ := hright.surjective.iterate n (0, 0)
  refine ⟨p, hp, ?_⟩
  intro q hq
  exact hleft.injective.iterate n (hq.trans hp.symm)