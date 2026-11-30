import OMAStatements.S_arxiv_2111_05698

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05698.main := by
  classical
  intro k t u v
  constructor
  · rintro ⟨σ, hσ⟩ i j
    rw [← hσ i, ← hσ j, σ.injective.eq_iff]
  · intro h
    let pick (x : Set.range u) : Fin t := Classical.choose x.property
    have hpick (x : Set.range u) : u (pick x) = x := Classical.choose_spec x.property
    let f (x : Set.range u) : Set.range v := ⟨v (pick x), pick x, rfl⟩
    have hf (i : Fin t) : (f ⟨u i, i, rfl⟩ : Fin k) = v i :=
      (h _ _).mp (hpick _)
    have hbij : Function.Bijective f := by
      constructor
      · intro x y hxy
        apply Subtype.ext
        exact (hpick x).symm.trans (((h _ _).mpr (congrArg Subtype.val hxy)).trans (hpick y))
      · intro y
        obtain ⟨i, hi⟩ := y.property
        exact ⟨⟨u i, i, rfl⟩, Subtype.ext ((hf i).trans hi)⟩
    let e := Equiv.ofBijective f hbij
    exact ⟨e.extendSubtype, fun i => (e.extendSubtype_apply_of_mem _ ⟨i, rfl⟩).trans (hf i)⟩
