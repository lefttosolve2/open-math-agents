import OMAStatements.S_mo_143124

theorem OMA.solution : type_of% @OMA.S_mo_143124.main := by
  intro S r hacyc _
  letI : PartialOrder S :=
    { le := Relation.ReflTransGen r
      le_refl := fun _ => Relation.ReflTransGen.refl
      le_trans := fun _ _ _ => Relation.ReflTransGen.trans
      le_antisymm := fun a b hab hba => by
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 hab with h | h
        · exact h.symm
        · exact absurd (h.trans_left hba) (hacyc a) }
  refine ⟨LinearExtension S ×ₗ ℤ, inferInstance, fun a => ?_,
    fun x => toLex (toLinearExtension x, (0:ℤ)), fun x y hr => ?_⟩
  · refine ⟨⟨toLex ((ofLex a).1, (ofLex a).2 - 1), ?_⟩,
      ⟨toLex ((ofLex a).1, (ofLex a).2 + 1), ?_⟩⟩
    · rw [Prod.Lex.covBy_iff]
      left
      refine ⟨rfl, ?_, ?_⟩
      · show (ofLex a).2 - 1 < (ofLex a).2
        omega
      · intro c h1 h2
        change (ofLex a).2 - 1 < c at h1
        change c < (ofLex a).2 at h2
        omega
    · rw [Prod.Lex.covBy_iff]
      left
      refine ⟨rfl, ?_, ?_⟩
      · show (ofLex a).2 < (ofLex a).2 + 1
        omega
      · intro c h1 h2
        change (ofLex a).2 < c at h1
        change c < (ofLex a).2 + 1 at h2
        omega
  · have hne : x ≠ y := by
      rintro rfl
      exact hacyc x (Relation.TransGen.single hr)
    have hle : x ≤ y := Relation.ReflTransGen.single hr
    rw [Prod.Lex.toLex_lt_toLex]
    left
    exact lt_of_le_of_ne (toLinearExtension.monotone hle) hne
