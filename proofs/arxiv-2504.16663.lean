import OMAStatements.S_arxiv_2504_16663

open OMA.S_arxiv_2504_16663

private lemma cells_cover {B : Type} [BooleanAlgebra B] {n : ℕ}
    (a : Fin (n + 1) → B) : Finset.univ.sup (cell a) = ⊤ := by
  classical
  let literal (i : Fin (n + 1)) (b : Bool) := if b then a i else (a i)ᶜ
  let indices : Finset (Fin (n + 1)) := Finset.univ
  let choices (_ : Fin (n + 1)) : Finset Bool := Finset.univ
  have hlit (i) : (choices i).sup (literal i) = ⊤ := by
    simp [choices, literal, Fintype.univ_bool]
  apply top_unique
  calc
    ⊤ = indices.inf (fun i => (choices i).sup (literal i)) := by simp [hlit]
    _ = (indices.pi choices).sup (fun g => indices.attach.inf fun i => literal i (g i i.2)) :=
      Finset.inf_sup indices choices literal
    _ ≤ Finset.univ.sup (cell a) := by
      apply Finset.sup_le
      intro g _
      let ε : Fin (n + 1) → Bool := fun i => g i (Finset.mem_univ i)
      have he : (indices.attach.inf fun i => literal i (g i i.2)) = cell a ε :=
        Finset.inf_attach indices (fun i => literal i (ε i))
      rw [he]
      exact Finset.le_sup (Finset.mem_univ ε)

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16663.main := by
  classical
  intro B _ n a x
  constructor
  · intro hx
    have hsides : ∀ ε, cell a ε ≤ x ∨ cell a ε ≤ xᶜ := by
      refine BooleanSubalgebra.closure_bot_sup_induction
        (p := fun y _ => ∀ ε, cell a ε ≤ y ∨ cell a ε ≤ yᶜ) ?_ ?_ ?_ ?_ hx
      · rintro y ⟨i, rfl⟩ ε
        have hc : cell a ε ≤ (if ε i then a i else (a i)ᶜ) :=
          Finset.inf_le (f := fun j => if ε j then a j else (a j)ᶜ) (Finset.mem_univ i)
        cases h : ε i with
        | false => exact Or.inr (by simpa [h] using hc)
        | true => exact Or.inl (by simpa [h] using hc)
      · intro ε
        exact Or.inr (by simp)
      · intro y _ z _ hy hz ε
        rcases hy ε with h | h
        · exact Or.inl (h.trans le_sup_left)
        rcases hz ε with h' | h'
        · exact Or.inl (h'.trans le_sup_right)
        · exact Or.inr (by simpa only [compl_sup] using le_inf h h')
      · intro y _ hy ε
        simpa only [compl_compl] using (hy ε).symm
    let s := Finset.univ.filter fun ε => cell a ε ≤ x
    refine ⟨s, le_antisymm ?_ (Finset.sup_le fun ε he => (Finset.mem_filter.mp he).2)⟩
    calc
      x = Finset.univ.sup (fun ε => x ⊓ cell a ε) := by
        rw [← Finset.sup_inf_distrib_left, cells_cover, inf_top_eq]
      _ ≤ s.sup (cell a) := by
        apply Finset.sup_le
        intro ε _
        by_cases he : cell a ε ≤ x
        · exact inf_le_right.trans (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ ε, he⟩))
        · have hd : x ⊓ cell a ε ≤ ⊥ := by
            simpa using inf_le_inf_left x ((hsides ε).resolve_left he)
          exact hd.trans bot_le
  · rintro ⟨s, rfl⟩
    let C := BooleanSubalgebra.closure (Set.range a)
    refine Finset.sup_mem (C : Set B) C.bot_mem (fun _ h _ h' => C.sup_mem h h') s _ ?_
    intro ε _
    refine Finset.inf_mem (C : Set B) C.top_mem (fun _ h _ h' => C.inf_mem h h') _ _ ?_
    intro i _
    have hi : a i ∈ C := BooleanSubalgebra.mem_closure_of_mem ⟨i, rfl⟩
    split_ifs
    · exact hi
    · exact C.compl_mem hi
