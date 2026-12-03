import OMAStatements.S_arxiv_2208_02726

open OMA.S_arxiv_2208_02726 Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_02726.main := by
  intro p _ n V hcard hdiag
  classical
  obtain ⟨a,ha,hd⟩ := hdiag
  obtain ⟨b,hb,hne⟩ : ∃ b ∈ V, b ≠ a := by
    by_contra! hn
    have he : V.card ≤ 1 := Finset.card_le_one_iff.mpr
      (fun hx hy => (hn _ hx).trans (hn _ hy).symm)
    omega
  let T : (Fin n → ZMod p) → ZMod p := fun v => if v=a then 1 else 0
  have hnempty : ¬ Fits V T ∅ := by
    rintro ⟨f,hf,hv⟩
    have he : f a=f b := hf a b (by simp)
    rw [hv a ha,hv b hb] at he
    exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [T,hne] using he)
  have hm (S : Finset (Fin n)) (hS : Fits V T S) :
      ∃ A ⊆ S, IsMinset V T A := by
    have wf : WellFounded (fun A B : Finset (Fin n) => A.card < B.card) :=
      (measure Finset.card).wf
    obtain ⟨A,⟨hAs,hAf⟩,hAmin⟩ := wf.has_min {A | A ⊆ S ∧ Fits V T A} ⟨S,Finset.Subset.rfl,hS⟩
    refine ⟨A,hAs,hAf,fun A' hlt hAf' => ?_⟩
    exact hAmin A' ⟨(Finset.ssubset_iff_subset_ne.mp hlt).1.trans hAs,hAf'⟩
      (Finset.card_lt_card hlt)
  have hall : Fits V T Finset.univ := ⟨T,fun x y h => congrArg T (funext fun i => h i (Finset.mem_univ i)),
    fun _ _ => rfl⟩
  obtain ⟨A,_,hA⟩ := hm _ hall
  obtain ⟨i,hi⟩ : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun he => hnempty (he ▸ hA.1))
  let S := Finset.univ.erase i
  have hS : Fits V T S := by
    let f : (Fin n → ZMod p) → ZMod p := fun v => if ∀ j ∈ S, v j=a j then 1 else 0
    refine ⟨f,?_,?_⟩
    · intro x y h
      have he : (∀ j ∈ S, x j=a j) ↔ (∀ j ∈ S, y j=a j) := by
        constructor <;> intro h' j hj
        · exact (h j hj).symm.trans (h' j hj)
        · exact (h j hj).trans (h' j hj)
      simp [f,he]
    · intro v hv
      by_cases he : v=a
      · subst v
        simp [f,T]
      · have hn : ¬ ∀ j ∈ S, v j=a j := by
          intro hn
          have hs (j : Fin n) (hj : j ∈ Finset.univ.filter (fun j => a j ≠ v j)) : j=i := by
            by_contra! hji
            exact (Finset.mem_filter.mp hj).2 (hn j (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩)).symm
          have hc := Finset.card_le_one_iff.mpr (fun hx hy => (hs _ hx).trans (hs _ hy).symm)
          have hd' := hd v hv he
          omega
        simp [f,T,hn,he]
  obtain ⟨B,hBsub,hB⟩ := hm S hS
  exact ⟨T,A,B,fun he => Finset.notMem_erase i _ (hBsub (he ▸ hi)),hA,hB⟩
