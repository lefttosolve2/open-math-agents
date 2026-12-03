import OMAStatements.S_arxiv_2111_05698

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05698.main := by
  intro k t u v
  constructor
  · rintro ⟨σ, hσ⟩ i j
    rw [← hσ i, ← hσ j, σ.apply_eq_iff_eq]
  · intro h
    classical
    let g : {x // x ∈ Set.range u} → {y // y ∈ Set.range v} :=
      fun x => ⟨v x.2.choose, ⟨_, rfl⟩⟩
    have hg : ∀ i, (g ⟨u i, ⟨i, rfl⟩⟩ : Fin k) = v i := by
      intro i
      have hs : u (Exists.choose (⟨i, rfl⟩ : ∃ j, u j = u i)) = u i :=
        (⟨i, rfl⟩ : ∃ j, u j = u i).choose_spec
      exact (h _ _).1 hs
    have ginj : Function.Injective g := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      apply Subtype.ext
      have e1 := congrArg Subtype.val hxy
      simp only [g] at e1
      have := (h _ _).2 e1
      rw [hx.choose_spec, hy.choose_spec] at this
      exact this
    have gsurj : Function.Surjective g := by
      rintro ⟨y, ⟨i, rfl⟩⟩
      exact ⟨⟨u i, ⟨i, rfl⟩⟩, Subtype.ext (hg i)⟩
    let e := Equiv.ofBijective g ⟨ginj, gsurj⟩
    refine ⟨e.extendSubtype, fun i => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem e (u i) ⟨i, rfl⟩]
    exact hg i
