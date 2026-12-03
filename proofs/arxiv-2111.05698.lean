import OMAStatements.S_arxiv_2111_05698
import Mathlib

/-!
A relabelling is injective, which gives the forward direction. Conversely, the map sending u i to
v i is well defined and injective on the range of u by the hypothesis; Mathlib extends such a
partial injection to a bijection of Fin k onto itself.
-/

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
  · intro H
    classical
    let f : Fin k → Fin k := fun x => if h : ∃ i, u i = x then v (Classical.choose h) else x
    have hf : ∀ i, f (u i) = v i := by
      intro i
      have h : ∃ j, u j = u i := ⟨i, rfl⟩
      simp only [f, dif_pos h]
      exact (H _ _).1 (Classical.choose_spec h)
    have hmaps : (Set.range u).MapsTo f (Finset.univ : Finset (Fin k)) :=
      fun x _ => Finset.mem_coe.2 (Finset.mem_univ _)
    have hinj : Set.InjOn f (Set.range u) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      rw [hf, hf] at h
      exact (H i j).2 h
    obtain ⟨g, hg⟩ := hmaps.exists_equiv_extend_of_card_eq (by simp) hinj
    refine ⟨g.trans (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x)), fun i => ?_⟩
    have := hg (u i) ⟨i, rfl⟩
    rw [hf] at this
    simpa using this
