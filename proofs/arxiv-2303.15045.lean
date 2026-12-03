import OMAStatements.S_arxiv_2303_15045

open OMA.S_arxiv_2303_15045

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_15045.main := by
  intro A X hX hAtom hNeg hConj hEx
  apply Set.Subset.antisymm hX
  rintro φ ⟨n,f,hf,h⟩
  have H (i : ℕ) (hi : i < n+1) : f ⟨i,hi⟩ ∈ X := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      obtain ⟨a,e⟩ | ⟨j,hj,e⟩ | ⟨j,hj,l,hl,e⟩ | ⟨j,hj,m,e⟩ := h ⟨i,hi⟩
      · rw [e]; exact hAtom a
      · rw [e]; exact hNeg _ (ih j.val hj j.isLt)
      · rw [e]; exact hConj (f j) (ih j.val hj j.isLt) (f l) (ih l.val hl l.isLt)
      · rw [e]; exact hEx _ _ (ih j.val hj j.isLt)
  rw [← hf]
  exact H n (Nat.lt_succ_self _)
