import OMAStatements.S_mo_335008

open OMA.S_mo_335008

theorem OMA.solution : type_of% @OMA.S_mo_335008.main := by
  let D : Diagram :=
    { stage := fun i => {b | (ofLex i).1 = 1 ∨ b = false}
      pointed := fun _ => Or.inr rfl
      inclusion := by
        intro i j hij b hb
        rcases hb with h | h
        · left
          have hle := (Prod.Lex.le_iff'.mp hij).1
          have hval := (ofLex j).1.isLt
          change ((ofLex i).1 : ℕ) ≤ ((ofLex j).1 : ℕ) at hle
          have hi : ((ofLex i).1 : ℕ) = 1 := congrArg Fin.val h
          apply Fin.ext
          simp only [Fin.val_one]
          omega
        · exact Or.inr h
      factorsAtSuccessor := fun _ _ h => h }
  let label : Quot (Transition D) → Bool :=
    Quot.lift (fun v => v.2.val) (fun _ _ h => h.2)
  let q : Vertex D := ⟨toLex (1, 0), true, Or.inl rfl⟩
  refine ⟨D, ?_⟩
  intro h
  obtain ⟨b, hb⟩ := h (Quot.mk _ q)
  have htrue := congrArg label hb
  change b.val = true at htrue
  have hfalse : b.val = false := by
    have hmem := b.property
    change (0 : Fin 2) = 1 ∨ b.val = false at hmem
    exact hmem.resolve_left (by decide)
  rw [hfalse] at htrue
  contradiction
