import OMAStatements.S_arxiv_2511_08515

open FirstOrder OMA.S_arxiv_2511_08515
open scoped FirstOrder

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_08515.main := by
  classical
  intro L _ A B _ _
  constructor
  · rintro ⟨f,hf,hfull⟩
    let s : B → A := fun b => (hf b).choose
    have hright : Function.RightInverse s f := fun b => (hf b).choose_spec
    let e : B ↪[L] A := {
      toEmbedding := ⟨s,hright.injective⟩
      map_fun' := fun {n} g _ => isEmptyElim g
      map_rel' := fun r x => by
        have he : f ∘ (s ∘ x) = x := funext fun i => hright (x i)
        simpa only [he] using (hfull r (s ∘ x)).symm }
    refine ⟨e, fun a _ => ⟨f a,?_⟩⟩
    intro n r x i
    rw [← hfull r (Function.update x i a), ← hfull r (Function.update x i (e (f a)))]
    have h : f ∘ Function.update x i a = f ∘ Function.update x i (e (f a)) := by
      funext j
      by_cases h : j = i
      · subst j
        simp only [Function.comp_apply,Function.update_self]
        exact (hright (f a)).symm
      · simp [Function.update_of_ne h]
    rw [h]
  · rintro ⟨e,he⟩
    let f (a : A) : B := if h : a ∈ Set.range e then h.choose else (he a h).choose
    have hfe (b : B) : f (e b) = b := by
      unfold f
      rw [dif_pos (Set.mem_range_self b)]
      exact e.injective (Exists.choose_spec (Set.mem_range_self b))
    have hrep (a : A) : Indistinguishable (L := L) a (e (f a)) := by
      unfold f
      split
      · rename_i h
        rw [h.choose_spec]
        exact fun _ _ _ => Iff.rfl
      · rename_i h
        exact (he a h).choose_spec
    refine ⟨f,fun b => ⟨e b,hfe b⟩,?_⟩
    intro n r x
    let y (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then e (f (x i)) else x i
    have hy (s : Finset (Fin n)) :
        Language.Structure.RelMap r (y s) ↔ Language.Structure.RelMap r x := by
      induction s using Finset.induction_on with
      | empty => simp [y]
      | @insert i s hi ih =>
        have hh : Function.update (y s) i (x i) = y s := by
          funext j
          by_cases hij : j = i
          · subst j
            simp [y,hi]
          · simp [Function.update_of_ne hij]
        have hg : Function.update (y s) i (e (f (x i))) = y (insert i s) := by
          funext j
          by_cases hij : j = i
          · subst j
            simp [y]
          · simp [y,Function.update_of_ne hij,hij]
        have h := hrep (x i) r (y s) i
        rw [hh,hg] at h
        exact h.symm.trans ih
    have hfull : (e : B → A) ∘ (f ∘ x) = y Finset.univ := by funext i; simp [y]
    have h := e.map_rel r (f ∘ x)
    rw [hfull] at h
    exact h.symm.trans (hy _)
