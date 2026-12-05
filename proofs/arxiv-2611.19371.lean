import OMAStatements.S_arxiv_2611_19371

open OMA.S_arxiv_2611_19371

private lemma increasingAfter {n : ℕ} (w : Equiv.Perm (Fin n)) (q : Fin n)
    (h : ∀ i j, i < j → w j < w i → i ≤ q) :
    ∀ i j, q < i → i < j → w i < w j := by
  intro i j hqi hij
  apply lt_of_le_of_ne
  · exact le_of_not_gt (fun hw ↦ (not_le_of_gt hqi) (h i j hij hw))
  · exact fun hw ↦ hij.ne (w.injective hw)

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19371.main := by
  intro n w q p
  constructor
  · rintro ⟨⟨hp, hq⟩, hmax⟩
    have hrow (i j : Fin n) (hij : i < j) (hw : w j < w i) :=
      Prod.Lex.le_iff.mp (hmax (a := toLex (i, w j)) ⟨hw, by simpa using hij⟩)
    have hinc := increasingAfter w q
      (fun i j hij hw ↦ (hrow i j hij hw).elim le_of_lt (fun h ↦ h.1.le))
    refine ⟨⟨hq, by simpa using hp⟩, ?_⟩
    intro a ha
    rcases (show (ofLex a).1 < (ofLex a).2 ∧ w (ofLex a).2 < w (ofLex a).1 from ha) with
      ⟨hij, hw⟩
    apply Prod.Lex.le_iff.mpr
    rcases hrow _ _ hij hw with hi | ⟨hi, hj⟩
    · exact Or.inl hi
    · refine Or.inr ⟨hi, le_of_not_gt (fun h ↦ ?_)⟩
      have := hinc _ _ hq h
      exact (not_lt_of_ge hj) (by simpa using this)
  · rintro ⟨⟨hq, hp⟩, hmax⟩
    have hrow (i j : Fin n) (hij : i < j) (hw : w j < w i) :=
      Prod.Lex.le_iff.mp (hmax (a := toLex (i, j)) ⟨hij, hw⟩)
    have hinc := increasingAfter w q
      (fun i j hij hw ↦ (hrow i j hij hw).elim le_of_lt (fun h ↦ h.1.le))
    refine ⟨⟨by simpa using hp, hq⟩, ?_⟩
    intro a ha
    rcases (show (ofLex a).2 < w (ofLex a).1 ∧ (ofLex a).1 < w.symm (ofLex a).2 from ha) with
      ⟨hw, hij⟩
    apply Prod.Lex.le_iff.mpr
    rcases hrow _ _ hij (by simpa using hw) with hi | ⟨hi, hj⟩
    · exact Or.inl hi
    · refine Or.inr ⟨hi, ?_⟩
      rcases hj.lt_or_eq with h | h
      · have := hinc _ _ (hi ▸ hij) h
        simpa using this.le
      · exact (w.symm.injective h).le
