import OMAStatements.S_mo_224714

open OMA.S_mo_224714

theorem OMA.solution : type_of% @OMA.S_mo_224714.main := by
  intro A B a
  constructor
  · let e : Option B ≃ treePart (B := B) a :=
      { toFun := fun
          | none => ⟨Sum.inl a, Or.inl rfl⟩
          | some b => ⟨Sum.inr b, Or.inr rfl⟩
        invFun := fun v =>
          match v.val with
          | Sum.inl _ => none
          | Sum.inr b => some b
        left_inv := by
          intro v
          cases v <;> rfl
        right_inv := by
          rintro ⟨x | b, h⟩
          · have hx : x = a := by simpa [treePart] using h
            subst x
            rfl
          · rfl }
    let f : SimpleGraph.starGraph (none : Option B) ≃g
        (completeBipartiteGraph A B).induce (treePart a) :=
      { toEquiv := e
        map_rel_iff' := by
          intro x y
          cases x <;> cases y <;> simp [e, completeBipartiteGraph] }
    exact f.isTree_iff.mp (SimpleGraph.isTree_starGraph none)
  · intro x hx y hy
    cases x <;> cases y <;> simp_all [treePart, completeBipartiteGraph]
