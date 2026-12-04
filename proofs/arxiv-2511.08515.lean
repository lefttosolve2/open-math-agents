import OMAStatements.S_arxiv_2511_08515

open FirstOrder OMA.S_arxiv_2511_08515
open scoped FirstOrder

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_08515.main := by
  intro L _ A B _ _
  classical
  constructor
  · rintro ⟨f, hsurj, hfull⟩
    let s : B → A := Function.surjInv hsurj
    have hs : ∀ b, f (s b) = b := Function.surjInv_eq hsurj
    let e : L.Embedding B A :=
      { toFun := s
        inj' := Function.injective_surjInv hsurj
        map_fun' := fun {n} g => isEmptyElim g
        map_rel' := fun {n} r x => by
          show Language.Structure.RelMap r (s ∘ x) ↔ Language.Structure.RelMap r x
          rw [← hfull r (s ∘ x)]
          convert Iff.rfl using 2
          funext i
          exact (hs (x i)).symm }
    refine ⟨e, fun a _ => ⟨f a, fun {n} r x i => ?_⟩⟩
    rw [← hfull r (Function.update x i a), ← hfull r (Function.update x i (e (f a)))]
    have h1 : f ∘ Function.update x i a = Function.update (f ∘ x) i (f a) :=
      Function.comp_update _ _ _ _
    have h2 : f ∘ Function.update x i (e (f a)) = Function.update (f ∘ x) i (f (e (f a))) :=
      Function.comp_update _ _ _ _
    rw [h1, h2]
    have : f (e (f a)) = f a := hs (f a)
    rw [this]
  · rintro ⟨e, he⟩
    let g : A → A := fun a => if h : a ∈ Set.range e then a else e (Classical.choose (he a h))
    have hg : ∀ a, ∃ b, g a = e b := by
      intro a
      by_cases h : a ∈ Set.range e
      · obtain ⟨b, hb⟩ := h
        exact ⟨b, by simp only [g, dif_pos (show a ∈ Set.range e from ⟨b, hb⟩)]; exact hb.symm⟩
      · exact ⟨Classical.choose (he a h), by simp only [g, dif_neg h]⟩
    have hind : ∀ a, Indistinguishable (L := L) a (g a) := by
      intro a
      unfold Indistinguishable
      intro n r x i
      by_cases h : a ∈ Set.range e
      · simp only [g, dif_pos h]
      · have hh : Indistinguishable (L := L) a (e (Classical.choose (he a h))) :=
          Classical.choose_spec (he a h)
        simp only [g, dif_neg h]
        exact hh r x i
    let f : A → B := fun a => Classical.choose (hg a)
    have hf : ∀ a, e (f a) = g a := fun a => (Classical.choose_spec (hg a)).symm
    refine ⟨f, fun b => ⟨e b, ?_⟩, fun {n} r x => ?_⟩
    · apply e.injective
      rw [hf]
      simp only [g, dif_pos (show e b ∈ Set.range e from ⟨b, rfl⟩)]
    · rw [← e.map_rel r (f ∘ x)]
      have hc : (e ∘ f ∘ x) = g ∘ x := funext fun i => hf (x i)
      rw [hc]
      have key : ∀ S : Finset (Fin n),
          (Language.Structure.RelMap r (fun i => if i ∈ S then g (x i) else x i) ↔
            Language.Structure.RelMap r x) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert j S hj ih =>
          rw [← ih]
          have h1 : (fun i => if i ∈ insert j S then g (x i) else x i) =
              Function.update (fun i => if i ∈ S then g (x i) else x i) j (g (x j)) := by
            funext i
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Function.update_of_ne hij]
          have h2 : (fun i => if i ∈ S then g (x i) else x i) =
              Function.update (fun i => if i ∈ S then g (x i) else x i) j (x j) := by
            funext i
            by_cases hij : i = j
            · subst hij; simp [hj]
            · simp [Function.update_of_ne hij]
          rw [h1]
          conv_rhs => rw [h2]
          exact (hind (x j) r _ j).symm
      have := key Finset.univ
      simp only [Finset.mem_univ, if_true] at this
      exact this
