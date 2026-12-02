import OMAStatements.S_mo_138237
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_138237.main := by
  intro V E k
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F, fun i => {e | F i ⊆ e.val}, fun x e => ?_⟩
    constructor
    · intro hx
      obtain ⟨I, hI⟩ := hF e.val e.property
      have hx' : x ∈ ⋃ i ∈ I, F i := hI ▸ hx
      simp only [Set.mem_iUnion] at hx'
      obtain ⟨i, hi, hxi⟩ := hx'
      refine ⟨i, hxi, ?_⟩
      show F i ⊆ e.val
      rw [hI]
      exact Set.subset_biUnion_of_mem hi
    · rintro ⟨i, hxi, hi⟩
      exact hi hxi
  · rintro ⟨L, R, h⟩
    refine ⟨L, fun e he => ⟨{i | (⟨e, he⟩ : E) ∈ R i}, ?_⟩⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · intro hx
      obtain ⟨i, hl, hr⟩ := (h x ⟨e, he⟩).1 hx
      exact ⟨i, hr, hl⟩
    · rintro ⟨i, hr, hl⟩
      exact (h x ⟨e, he⟩).2 ⟨i, hl, hr⟩
