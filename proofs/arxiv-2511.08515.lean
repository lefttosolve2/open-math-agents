import OMAStatements.S_arxiv_2511_08515

open FirstOrder OMA.S_arxiv_2511_08515
open scoped FirstOrder

private theorem replaceTuple {L : Language} {A : Type*} [L.Structure A]
    {n : ℕ} (r : L.Relations n) (u v : Fin n → A)
    (twins : ∀ i, Indistinguishable (L := L) (u i) (v i)) :
    Language.Structure.RelMap r u ↔ Language.Structure.RelMap r v := by
  have replaceOn (s : Finset (Fin n)) (w : Fin n → A)
      (hw : ∀ i ∉ s, w i = u i)
      (hwt : ∀ i ∈ s, Indistinguishable (L := L) (u i) (w i)) :
      Language.Structure.RelMap r u ↔ Language.Structure.RelMap r w := by
    induction s using Finset.induction_on generalizing w with
    | empty =>
      have heq : w = u := funext fun i => hw i (Finset.notMem_empty i)
      rw [heq]
    | @insert i s hi ih =>
      let w' := Function.update w i (u i)
      have heq (j : Fin n) (hj : j ∉ s) : w' j = u j := by
        by_cases hji : j = i
        · subst j
          simp [w']
        · exact (Function.update_of_ne hji _ _).trans
            (hw j (by simpa [hji] using hj))
      have ht (j : Fin n) (hj : j ∈ s) :
          Indistinguishable (L := L) (u j) (w' j) := by
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        rw [show w' j = w j from Function.update_of_ne hji _ _]
        intro k q t l
        exact hwt j (Finset.mem_insert_of_mem hj) q t l
      have hstep := hwt i (Finset.mem_insert_self i s) r w i
      rw [Function.update_eq_self] at hstep
      exact (ih w' heq ht).trans hstep
  exact replaceOn Finset.univ v (by simp) (fun i _ => twins i)

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_08515.main := by
  classical
  intro L hL A B _ _
  constructor
  · rintro ⟨f, hf, full⟩
    obtain ⟨g, hg⟩ := hf.hasRightInverse
    let e : B ↪[L] A :=
      { toFun := g
        inj' := hg.injective
        map_fun' := fun {_} fn _ => (hL _).elim fn
        map_rel' := fun {_} r t => by
          have he : f ∘ (g ∘ t) = t := funext fun i => hg (t i)
          simpa only [he] using (full r (g ∘ t)).symm }
    refine ⟨e, fun a _ => ⟨f a, ?_⟩⟩
    intro n r t i
    have he : f ∘ Function.update t i a = f ∘ Function.update t i (g (f a)) := by
      funext j
      by_cases hji : j = i
      · subst j
        simpa only [Function.comp_apply, Function.update_self] using (hg (f a)).symm
      · simp only [Function.comp_apply, Function.update_of_ne hji]
    rw [← full r (Function.update t i a), he, full]
    rfl
  · rintro ⟨e, he⟩
    let f (a : A) : B :=
      if ha : a ∈ Set.range e then Classical.choose ha else Classical.choose (he a ha)
    have hfe (b : B) : f (e b) = b := by
      have hb : e b ∈ Set.range e := ⟨b, rfl⟩
      exact e.injective (by simpa only [f, dif_pos hb] using Classical.choose_spec hb)
    have ht (a : A) : Indistinguishable (L := L) a (e (f a)) := by
      by_cases ha : a ∈ Set.range e
      · have h : e (f a) = a := by simpa only [f, dif_pos ha] using Classical.choose_spec ha
        simpa only [h] using (show Indistinguishable (L := L) a a from fun _ _ _ => Iff.rfl)
      · simpa only [f, dif_neg ha] using Classical.choose_spec (he a ha)
    refine ⟨f, fun b => ⟨e b, hfe b⟩, ?_⟩
    intro n r t
    exact (e.map_rel r (f ∘ t)).symm.trans
      (replaceTuple r t (e ∘ (f ∘ t)) (fun i => ht (t i))).symm
