import OMAStatements.S_arxiv_2111_05698
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05698.main := by
  intro k t u v
  constructor
  · rintro ⟨σ, hσ⟩ i j
    constructor
    · intro h
      rw [← hσ i, ← hσ j, h]
    · intro h
      rw [← hσ i, ← hσ j] at h
      exact σ.injective h
  · intro h
    classical
    let f : {x // x ∈ Set.range u} → {x // x ∈ Set.range v} :=
      fun x => ⟨v x.2.choose, Set.mem_range_self _⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x y hxy
        have h1 : v x.2.choose = v y.2.choose := congrArg Subtype.val hxy
        have h2 := (h _ _).2 h1
        rw [x.2.choose_spec, y.2.choose_spec] at h2
        exact Subtype.ext h2
      · rintro ⟨y, i, rfl⟩
        refine ⟨⟨u i, Set.mem_range_self i⟩, ?_⟩
        apply Subtype.ext
        change v _ = v i
        apply (h _ _).1
        exact (Set.mem_range_self i : u i ∈ Set.range u).choose_spec
    let e := Equiv.ofBijective f hf
    refine ⟨e.extendSubtype, fun i => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem e (u i) (Set.mem_range_self i)]
    change v _ = v i
    apply (h _ _).1
    exact (Set.mem_range_self i : u i ∈ Set.range u).choose_spec
