import OMAStatements.S_arxiv_2111_05698

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05698.main := by
  classical
  intro k t u v
  constructor
  · rintro ⟨σ,hσ⟩ i j
    rw [← hσ i, ← hσ j, σ.apply_eq_iff_eq]
  · intro h
    let f : range u → range v := fun a => ⟨v a.property.choose, mem_range_self _⟩
    have hu (i : Fin t) : f ⟨u i,mem_range_self i⟩ = ⟨v i,mem_range_self i⟩ := by
      apply Subtype.ext
      exact (h _ _).mp (Exists.choose_spec (show u i ∈ range u from mem_range_self i))
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨x,⟨i,rfl⟩⟩ ⟨y,⟨j,rfl⟩⟩ he
        rw [hu,hu] at he
        exact Subtype.ext ((h i j).mpr (congrArg Subtype.val he))
      · rintro ⟨y,⟨i,rfl⟩⟩
        exact ⟨⟨u i,mem_range_self i⟩,hu i⟩
    let e := Equiv.ofBijective f hf
    refine ⟨e.extendSubtype,fun i => ?_⟩
    rw [e.extendSubtype_apply_of_mem _ (mem_range_self i)]
    exact congrArg Subtype.val (hu i)
